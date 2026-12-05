module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.HilbertTransformSmooth

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Distributional First Calderón Commutator, Kernel Representation, and Weak Boundedness

This module establishes the explicit formula for the Hilbert transform of interval indicators,
constructs the distributional first Calderón commutator
`calderonCommutatorDistOp : 𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` associated to a Lipschitz profile
$A : \mathbb{R} \to \mathbb{R}$, proves its antisymmetry, and verifies its off-diagonal kernel
representation (`MeasureTheory.HasOffDiagonalKernelRep`) and weak boundedness property
(`MeasureTheory.HasWeakBoundednessProperty`). All results are proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.ae_hilbertTransform_indicator_Icc`: explicit formula
  $H(\mathbf{1}_{[a, b]})(x) = \pi^{-1} \log \lvert \frac{x - a}{x - b} \rvert$ for almost every
  $x \notin \{a, b\}$.
* `Papers.arxiv_2308_10887.calderonCommutatorDistOp`: canonical distributional first Calderón
  commutator $\mathcal{C}_A : \mathcal{D}(\top, \mathbb{R}) \toL[\mathbb{R}]
  \mathcal{D}'(\top, \mathbb{C})$ defined via integration by parts against $A'$.
* `Papers.arxiv_2308_10887.calderonCommutatorDistOp_antisymm`: antisymmetry
  $\langle \mathcal{C}_A \varphi, \psi \rangle = -\langle \mathcal{C}_A \psi, \varphi \rangle$.
* `Papers.arxiv_2308_10887.hasOffDiagonalKernelRep_calderonCommutatorDistOp`: off-diagonal
  representation by `calderonCommutatorKernel A`.
* `Papers.arxiv_2308_10887.hasWeakBoundednessProperty_calderonCommutatorDistOp`: weak
  boundedness property of order `1` with constant `4 * L`.

## Source correspondence

* `main.tex`: §1.4 and §4.1 (distributional formulation of the
  first Calderón commutator and David–Journé off-diagonal and weak boundedness hypotheses).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_10887

/-! ### 1. Hilbert Transform of Interval Indicators -/

private lemma hilbertTransform_indicator_Icc_outside (a b : ℝ) (hab : a ≤ b) :
    ∀ᵐ x : ℝ, x ∉ Set.Icc a b →
      MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x =
        ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ) := by
  have hvan : ∀ᵐ x : ℝ, x ∉ Set.Icc a b → intervalIndicatorL2 a b x = 0 := by
    filter_upwards [coeFn_intervalIndicatorL2 a b] with x hx hmem
    rw [hx, indicator_of_notMem hmem]
  filter_upwards [MeasureTheory.ae_hilbertTransform_eq_integral (intervalIndicatorL2 a b)
      isCompact_Icc hvan] with x hx hx_out
  rw [hx hx_out]
  have hint1 : ∫ y, ((Real.pi * (x - y))⁻¹ : ℝ) • intervalIndicatorL2 a b y =
      ∫ y in Set.Icc a b, Complex.ofRealCLM ((Real.pi * (x - y))⁻¹) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ((coeFn_intervalIndicatorL2 a b).mono fun y hy ↦ ?_)
    dsimp only; rw [hy]
    by_cases hy0 : y ∈ Set.Icc a b <;> simp [hy0, Complex.real_smul]
  have hne : ∀ y ∈ Set.Icc a b, x - y ≠ 0 := fun y hy heq ↦
    hx_out (by rwa [sub_eq_zero.mp heq])
  have hint_real : IntegrableOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹) (Set.Icc a b) volume :=
    ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun y hy ↦ mul_ne_zero Real.pi_ne_zero (hne y hy))
  rw [hint1, Complex.ofRealCLM.integral_comp_comm hint_real]
  change (((∫ y in Set.Icc a b, (Real.pi * (x - y))⁻¹) : ℝ) : ℂ) = _
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simp_rw [mul_inv]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) x]
  congr 1
  rcases lt_or_gt_of_ne (fun h : x = a ↦ hx_out ⟨h.ge, h ▸ hab⟩) with hxa | hax
  · have hxb : x < b := hxa.trans_le hab
    have h1 : x - b < 0 := sub_neg.mpr hxb
    have h2 : x - a < 0 := sub_neg.mpr hxa
    have heq : ∫ u in (x - b)..(x - a), u⁻¹ = -∫ v in (a - x)..(b - x), v⁻¹ := by
      have hc := intervalIntegral.integral_comp_neg (fun v : ℝ ↦ v⁻¹) (a := a - x) (b := b - x)
      simp only [neg_sub, inv_neg, intervalIntegral.integral_neg] at hc
      linarith
    rw [heq, integral_inv_of_pos (sub_pos.mpr hxa) (sub_pos.mpr hxb),
      abs_of_neg h2, abs_of_neg h1, neg_sub, neg_sub,
      ← Real.log_inv, inv_div]
  · have hbx : b < x := by
      by_contra hle
      exact hx_out ⟨hax.le, not_lt.mp hle⟩
    rw [integral_inv_of_pos (sub_pos.mpr hbx) (sub_pos.mpr hax),
      abs_of_pos (sub_pos.mpr hax), abs_of_pos (sub_pos.mpr hbx)]

private lemma integral_hilbertSmoothApply_Icc {a b : ℝ} (hlt : a < b)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hψ_supp : tsupport (ψ : ℝ → ℝ) ⊆ Set.Icc (a + δ) (b - δ)) :
    ∫ x in a..b, hilbertSmoothApply ψ x =
      -∫ u in a..b, ψ u * (Real.pi⁻¹ * Real.log (|u - a| / |u - b|)) := by
  obtain ⟨_, M₁, _, _, hM₁, _, _, _, hlip_ψ⟩ := exists_sup_and_lip_testFunction ψ
  have htrunc_x : ∀ x ∈ Set.Icc a b, hilbertSmoothApply ψ x =
      Real.pi⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (b - a), (ψ (x - t) - ψ (x + t)) / t := fun x hx ↦ by
    rw [hilbertSmoothApply_def]; congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht0 : 0 < t
    · by_cases htba : t ≤ b - a
      · rw [indicator_of_mem (show t ∈ Set.Ioi 0 from ht0),
          indicator_of_mem (show t ∈ Set.Ioc 0 (b - a) from ⟨ht0, htba⟩)]
      · rw [indicator_of_mem (show t ∈ Set.Ioi 0 from ht0),
          indicator_of_notMem (show t ∉ Set.Ioc 0 (b - a) from fun hm ↦ htba hm.2)]
        have h1 : x - t ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
          have := (hψ_supp hm).1; linarith [hx.2, not_le.mp htba]
        have h2 : x + t ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
          have := (hψ_supp hm).2; linarith [hx.1, not_le.mp htba]
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
          sub_self, zero_div]
    · rw [indicator_of_notMem (show t ∉ Set.Ioi 0 from ht0),
        indicator_of_notMem (show t ∉ Set.Ioc 0 (b - a) from fun hm ↦ ht0 hm.1)]
  rw [intervalIntegral.integral_of_le hlt.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    show ∫ x in Set.Icc a b, hilbertSmoothApply ψ x = Real.pi⁻¹ * ∫ x in Set.Icc a b,
      ∫ t in Set.Ioc (0 : ℝ) (b - a), (ψ (x - t) - ψ (x + t)) / t by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc htrunc_x]
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (b - a))) := ⟨by simp⟩
  have hprod1 : Integrable (fun p : ℝ × ℝ ↦ (ψ (p.1 - p.2) - ψ (p.1 + p.2)) / p.2)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Ioc (0 : ℝ) (b - a)))) := by
    rw [Measure.prod_restrict]
    refine (integrableOn_const (C := 2 * M₁) (by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne
        measure_Ioc_lt_top.ne)).mono'
      ((((ψ.continuous.comp (continuous_fst.sub continuous_snd)).sub
        (ψ.continuous.comp (continuous_fst.add continuous_snd))).measurable.div
        measurable_snd).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)] with ⟨x, t⟩ hp
    have ht : 0 < t := hp.2.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |ψ (x - t) - ψ (x + t)| ≤ M₁ * |(x - t) - (x + t)| := hlip_ψ _ _
      _ = 2 * M₁ * t := by
          rw [show (x - t) - (x + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)]
          ring
  rw [integral_integral_swap hprod1]
  have hinner_t : ∀ t ∈ Set.Ioc (0 : ℝ) (b - a),
      ∫ x in Set.Icc a b, (ψ (x - t) - ψ (x + t)) / t =
        ((∫ u in Set.Icc a b, (Set.Ioc a (a + t)).indicator (fun u ↦ ψ u) u) -
          ∫ u in Set.Icc a b, (Set.Ioc (b - t) b).indicator (fun u ↦ ψ u) u) / t :=
    fun t ⟨ht0, htba⟩ ↦ by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le,
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub (f := fun x : ℝ ↦ ψ (x - t)) (g := fun x : ℝ ↦ ψ (x + t))
          (a := a) (b := b)
          ((ψ.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable a b)
          ((ψ.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable a b)]
      congr 1
      have hs1 : ∫ x in a..b, ψ (x - t) = ∫ u in (a - t)..(b - t), ψ u :=
        intervalIntegral.integral_comp_sub_right (fun u ↦ ψ u) t
      have hs2 : ∫ x in a..b, ψ (x + t) = ∫ u in (a + t)..(b + t), ψ u :=
        intervalIntegral.integral_comp_add_right (fun u ↦ ψ u) t
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (f := (ψ : ℝ → ℝ))
        (a := a - t) (b := a) (c := b - t)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)).symm
      have hsplit1' := (intervalIntegral.integral_add_adjacent_intervals (f := (ψ : ℝ → ℝ))
        (a := a) (b := b - t) (c := b)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)).symm
      have hzero1 : ∫ u in (a - t)..a, ψ u = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Set.Ioc (a - t) a
        · rw [indicator_of_mem hu]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hψ_supp hm).1, hu.2]
        · exact indicator_of_notMem hu _
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (f := (ψ : ℝ → ℝ))
        (a := a + t) (b := b) (c := b + t)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)).symm
      have hsplit2' := (intervalIntegral.integral_add_adjacent_intervals (f := (ψ : ℝ → ℝ))
        (a := a) (b := a + t) (c := b)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)
        (ψ.continuous.intervalIntegrable (μ := volume) _ _)).symm
      have hzero2 : ∫ u in b..(b + t), ψ u = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Set.Ioc b (b + t)
        · rw [indicator_of_mem hu]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hψ_supp hm).2, hu.1]
        · exact indicator_of_notMem hu _
      have hind1 : ∫ u in Set.Icc a b, (Set.Ioc a (a + t)).indicator (fun u ↦ ψ u) u =
          ∫ u in a..(a + t), ψ u := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          setIntegral_indicator (measurableSet_Ioc (a := a) (b := a + t)),
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith)),
          intervalIntegral.integral_of_le (by linarith)]
      have hind2 : ∫ u in Set.Icc a b, (Set.Ioc (b - t) b).indicator (fun u ↦ ψ u) u =
          ∫ u in (b - t)..b, ψ u := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          setIntegral_indicator (measurableSet_Ioc (a := b - t) (b := b)),
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by linarith)),
          intervalIntegral.integral_of_le (by linarith)]
      have hlin : (∫ u in a..(b - t), ψ u) - ∫ u in (a + t)..b, ψ u =
          (∫ u in a..(a + t), ψ u) - ∫ u in (b - t)..b, ψ u := by linarith [hsplit1', hsplit2']
      rw [hs1, hs2, hsplit1, hsplit2, hzero1, hzero2, hind1, hind2]; linarith
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_t]
  have hmeas_prod_fin : (volume.prod volume) (Set.Ioc (0 : ℝ) (b - a) ×ˢ Set.Icc a b) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Icc_lt_top.ne
  have hI1 : Integrable (fun p : ℝ × ℝ ↦
      (Set.Ioc a (a + p.1)).indicator (fun u ↦ ψ u) p.2 / p.1)
      ((volume.restrict (Set.Ioc (0 : ℝ) (b - a))).prod (volume.restrict (Set.Icc a b))) := by
    rw [Measure.prod_restrict]
    have hset : MeasurableSet {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ a + p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.add measurable_fst))
    rw [show (fun p : ℝ × ℝ ↦ (Set.Ioc a (a + p.1)).indicator (fun u ↦ ψ u) p.2 / p.1) =
        fun p : ℝ × ℝ ↦
          {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ a + p.1}.indicator (fun p ↦ ψ p.2) p / p.1 from
      funext fun ⟨t, u⟩ ↦ by by_cases h : a < u ∧ u ≤ a + t <;> simp [Set.indicator, h]]
    refine (integrableOn_const (C := M₁) hmeas_prod_fin).mono'
      (((ψ.continuous.comp continuous_snd).measurable.indicator hset).div
        measurable_fst).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with ⟨t, u⟩ hp
    have ht : 0 < t := hp.1.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    by_cases hu : a < u ∧ u ≤ a + t
    · rw [indicator_of_mem hu]
      have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := (hψ_supp hm).1; linarith
      calc |ψ u| = |ψ u - ψ a| := by rw [hψa, sub_zero]
        _ ≤ M₁ * |u - a| := hlip_ψ u a
        _ ≤ M₁ * t := mul_le_mul_of_nonneg_left
            (by rw [abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2]) hM₁
    · rw [indicator_of_notMem hu, abs_zero]; positivity
  have hI2 : Integrable (fun p : ℝ × ℝ ↦
      (Set.Ioc (b - p.1) b).indicator (fun u ↦ ψ u) p.2 / p.1)
      ((volume.restrict (Set.Ioc (0 : ℝ) (b - a))).prod (volume.restrict (Set.Icc a b))) := by
    rw [Measure.prod_restrict]
    have hset : MeasurableSet {p : ℝ × ℝ | b - p.1 < p.2 ∧ p.2 ≤ b} :=
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    rw [show (fun p : ℝ × ℝ ↦ (Set.Ioc (b - p.1) b).indicator (fun u ↦ ψ u) p.2 / p.1) =
        fun p : ℝ × ℝ ↦
          {p : ℝ × ℝ | b - p.1 < p.2 ∧ p.2 ≤ b}.indicator (fun p ↦ ψ p.2) p / p.1 from
      funext fun ⟨t, u⟩ ↦ by by_cases h : b - t < u ∧ u ≤ b <;> simp [Set.indicator, h]]
    refine (integrableOn_const (C := M₁) hmeas_prod_fin).mono'
      (((ψ.continuous.comp continuous_snd).measurable.indicator hset).div
        measurable_fst).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with ⟨t, u⟩ hp
    have ht : 0 < t := hp.1.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    by_cases hu : b - t < u ∧ u ≤ b
    · rw [indicator_of_mem hu]
      have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := (hψ_supp hm).2; linarith
      calc |ψ u| = |ψ u - ψ b| := by rw [hψb, sub_zero]
        _ ≤ M₁ * |u - b| := hlip_ψ u b
        _ ≤ M₁ * t := mul_le_mul_of_nonneg_left
            (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]) hM₁
    · rw [indicator_of_notMem hu, abs_zero]; positivity
  have hsub_t : ∫ t in Set.Ioc (0 : ℝ) (b - a),
      ((∫ u in Set.Icc a b, (Set.Ioc a (a + t)).indicator (fun u ↦ ψ u) u) -
        ∫ u in Set.Icc a b, (Set.Ioc (b - t) b).indicator (fun u ↦ ψ u) u) / t =
      (∫ t in Set.Ioc (0 : ℝ) (b - a),
        ∫ u in Set.Icc a b, (Set.Ioc a (a + t)).indicator (fun u ↦ ψ u) u / t) -
      ∫ t in Set.Ioc (0 : ℝ) (b - a),
        ∫ u in Set.Icc a b, (Set.Ioc (b - t) b).indicator (fun u ↦ ψ u) u / t := by
    rw [← integral_sub hI1.integral_prod_left hI2.integral_prod_left]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only; rw [sub_div, integral_div, integral_div]
  rw [hsub_t,
    integral_integral_swap
      (f := fun t u : ℝ ↦ (Set.Ioc a (a + t)).indicator (fun u ↦ ψ u) u / t) hI1,
    integral_integral_swap
      (f := fun t u : ℝ ↦ (Set.Ioc (b - t) b).indicator (fun u ↦ ψ u) u / t) hI2,
    ← integral_sub hI1.integral_prod_right hI2.integral_prod_right,
    intervalIntegral.integral_of_le hlt.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← integral_neg,
    show ∫ u in Set.Icc a b, -(ψ u * (Real.pi⁻¹ * Real.log (|u - a| / |u - b|))) =
      Real.pi⁻¹ * ∫ u in Set.Icc a b, -(ψ u * Real.log (|u - a| / |u - b|)) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by ring]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
  by_cases hu_supp : u ∈ tsupport (ψ : ℝ → ℝ)
  · obtain ⟨hua, hub⟩ := hψ_supp hu_supp
    have hev1 : ∫ t in Set.Ioc (0 : ℝ) (b - a),
        (Set.Ioc a (a + t)).indicator (fun u ↦ ψ u) u / t = ψ u * Real.log ((b - a) / (u - a)) := by
      have hcongr : ∫ t in Set.Ioc (0 : ℝ) (b - a),
          (Set.Ioc a (a + t)).indicator (fun u ↦ ψ u) u / t =
          ∫ t in (u - a)..(b - a), ψ u * t⁻¹ := by
        rw [intervalIntegral.integral_of_le (by linarith),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (u - a))] with t (ht_ne : t ≠ u - a)
        by_cases ht1 : 0 < t ∧ t ≤ b - a
        · by_cases ht2 : u - a ≤ t
          · rw [indicator_of_mem ht1,
              indicator_of_mem (show u ∈ Set.Ioc a (a + t) from ⟨by linarith, by linarith⟩),
              indicator_of_mem (show t ∈ Set.Ioc (u - a) (b - a) from
                ⟨lt_of_le_of_ne ht2 ht_ne.symm, ht1.2⟩), div_eq_mul_inv]
          · rw [indicator_of_mem ht1,
              indicator_of_notMem (show u ∉ Set.Ioc a (a + t) from
                fun hm ↦ ht2 (by linarith [hm.2])),
              indicator_of_notMem (show t ∉ Set.Ioc (u - a) (b - a) from
                fun hm ↦ ht2 hm.1.le), zero_div]
        · rw [indicator_of_notMem ht1, indicator_of_notMem (show t ∉ Set.Ioc (u - a) (b - a) from
            fun hm ↦ ht1 ⟨by linarith [hm.1], hm.2⟩)]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by linarith) (by linarith)]
    have hev2 : ∫ t in Set.Ioc (0 : ℝ) (b - a),
        (Set.Ioc (b - t) b).indicator (fun u ↦ ψ u) u / t = ψ u * Real.log ((b - a) / (b - u)) := by
      have hcongr : ∫ t in Set.Ioc (0 : ℝ) (b - a),
          (Set.Ioc (b - t) b).indicator (fun u ↦ ψ u) u / t =
          ∫ t in (b - u)..(b - a), ψ u * t⁻¹ := by
        rw [intervalIntegral.integral_of_le (by linarith),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (b - u))] with t (ht_ne : t ≠ b - u)
        by_cases ht1 : 0 < t ∧ t ≤ b - a
        · by_cases ht2 : b - u ≤ t
          · have ht2' : b - u < t := lt_of_le_of_ne ht2 ht_ne.symm
            rw [indicator_of_mem ht1,
              indicator_of_mem (show u ∈ Set.Ioc (b - t) b from ⟨by linarith, by linarith⟩),
              indicator_of_mem (show t ∈ Set.Ioc (b - u) (b - a) from ⟨ht2', ht1.2⟩),
              div_eq_mul_inv]
          · rw [indicator_of_mem ht1,
              indicator_of_notMem (show u ∉ Set.Ioc (b - t) b from
                fun hm ↦ ht2 (by linarith [hm.1])),
              indicator_of_notMem (show t ∉ Set.Ioc (b - u) (b - a) from
                fun hm ↦ ht2 hm.1.le), zero_div]
        · rw [indicator_of_notMem ht1, indicator_of_notMem (show t ∉ Set.Ioc (b - u) (b - a) from
            fun hm ↦ ht1 ⟨by linarith [hm.1], hm.2⟩)]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by linarith) (by linarith)]
    rw [hev1, hev2, abs_of_pos (by linarith), abs_of_neg (by linarith), neg_sub]
    have hlog_sub : Real.log ((b - a) / (u - a)) - Real.log ((b - a) / (b - u)) =
        Real.log ((b - u) / (u - a)) := by
      rw [← Real.log_div (div_ne_zero (by linarith) (by linarith))
        (div_ne_zero (by linarith) (by linarith))]
      congr 1; field_simp [(by linarith : b - a ≠ 0), (by linarith : u - a ≠ 0),
        (by linarith : b - u ≠ 0)]
    have hlog_inv : Real.log ((u - a) / (b - u)) = -Real.log ((b - u) / (u - a)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv]; linear_combination ψ u * hlog_sub
  · simp [Set.indicator, image_eq_zero_of_notMem_tsupport hu_supp]

/-- Explicit formula for the Hilbert transform of an interval indicator $\mathbf{1}_{[a, b]}$:
for $a \le b$ and almost every $x \notin \{a, b\}$,
$$H(\mathbf{1}_{[a, b]})(x) = \frac{1}{\pi} \log \left\lvert \frac{x - a}{x - b} \right\rvert.$$ -/
theorem ae_hilbertTransform_indicator_Icc (a b : ℝ) (hab : a ≤ b) :
    ∀ᵐ x : ℝ, x ∉ ({a, b} : Set ℝ) →
      MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x =
        ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ) := by
  rcases hab.eq_or_lt with rfl | hlt
  · filter_upwards [hilbertTransform_indicator_Icc_outside a a le_rfl] with x hx hne
    exact hx fun hm ↦ hne (Or.inl (le_antisymm hm.2 hm.1))
  · have hinside : ∀ᵐ x : ℝ, x ∈ Set.Ioo a b →
        MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x =
          ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ) := by
      let δn : ℕ → ℝ := fun n ↦ (b - a) / (8 * ((n : ℝ) + 1))
      have hδn_pos : ∀ n : ℕ, 0 < δn n := fun n ↦ by dsimp [δn]; positivity
      have h2δn : ∀ n : ℕ, 2 * δn n < (b - a) / 2 := fun n ↦ by
        dsimp [δn]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [sub_pos.mpr hlt]
      let βn : ℕ → ContDiffBump ((a + b) / 2) := fun n ↦
        ⟨(b - a) / 2 - 2 * δn n, (b - a) / 2 - δn n,
          by have := h2δn n; linarith, by have := hδn_pos n; linarith⟩
      have hβn_supp : ∀ n : ℕ, tsupport ((βn n : ℝ → ℝ)) ⊆ Set.Icc (a + δn n) (b - δn n) :=
        fun n x hx ↦ by
          rw [(βn n).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
          dsimp [βn] at hx; constructor <;> linarith
      have hae_n : ∀ n : ℕ, ∀ᵐ x : ℝ,
          (βn n x : ℂ) * (MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x -
            ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ)) = 0 := fun n ↦ by
        let Ln : ℝ → ℝ := fun x ↦
          Real.pi⁻¹ * Real.log (max (δn n / 2) |x - a| / max (δn n / 2) |x - b|)
        have hLn_cont : Continuous Ln := continuous_const.mul (Continuous.log
          ((continuous_const.max (continuous_id.sub continuous_const).norm).div
            (continuous_const.max (continuous_id.sub continuous_const).norm) fun _ ↦
              (lt_of_lt_of_le (half_pos (hδn_pos n)) (le_max_left _ _)).ne')
          fun _ ↦ (div_pos (lt_of_lt_of_le (half_pos (hδn_pos n)) (le_max_left _ _))
            (lt_of_lt_of_le (half_pos (hδn_pos n)) (le_max_left _ _))).ne')
        have hβn_eq_Ln : ∀ x : ℝ,
            (βn n x : ℂ) * ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ) =
              (βn n x : ℂ) * (Ln x : ℂ) := fun x ↦ by
          by_cases hx : x ∈ tsupport ((βn n : ℝ → ℝ))
          · obtain ⟨hxa, hxb⟩ := hβn_supp n hx; have hδ := hδn_pos n
            have ha_abs : |x - a| = x - a := abs_of_pos (by linarith)
            have hb_abs : |x - b| = b - x := by rw [abs_sub_comm, abs_of_pos (by linarith)]
            dsimp [Ln]
            rw [max_eq_right (by linarith [ha_abs]), max_eq_right (by linarith [hb_abs])]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g hg hgc ↦ ?_
        · have h1 := (((Lp.memLp
              (MeasureTheory.hilbertTransform (intervalIndicatorL2 a b))).locallyIntegrable
            (by norm_num)).integrable_smul_left_of_hasCompactSupport
            (βn n).continuous (βn n).hasCompactSupport).locallyIntegrable
          have h2 : LocallyIntegrable (fun x : ℝ ↦
              (βn n x : ℂ) * ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ)) volume := by
            rw [funext hβn_eq_Ln]
            exact ((Complex.continuous_ofReal.comp (βn n).continuous).mul
              (Complex.continuous_ofReal.comp hLn_cont)).locallyIntegrable
          exact (h1.sub h2).congr (.of_forall fun x ↦ by
            dsimp only [Pi.sub_apply]; rw [Complex.real_smul]; ring)
        · let ψFun : ℝ → ℝ := fun x ↦ g x * βn n x
          have hψ_cs : HasCompactSupport ψFun := (βn n).hasCompactSupport.mul_left
          let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
            ⟨ψFun, (hg.of_le (by exact_mod_cast le_top)).mul (βn n).contDiff, hψ_cs, subset_univ _⟩
          have hψ_apply : ∀ x : ℝ, ψ x = g x * βn n x := fun _ ↦ rfl
          have hψ_supp : tsupport (ψ : ℝ → ℝ) ⊆ Set.Icc (a + δn n) (b - δn n) :=
            (tsupport_mul_subset_right (f := g) (g := (βn n : ℝ → ℝ))).trans (hβn_supp n)
          have hpair1 : ∫ x : ℝ, g x • ((βn n x : ℂ) *
              MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x) =
              -∫ x in Set.Icc a b, (hilbertSmoothApply ψ x : ℂ) := by
            have h1 : ∫ x : ℝ, g x • ((βn n x : ℂ) *
                MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x) =
                inner ℂ (MeasureTheory.testFunctionToLpComplex ψ)
                  (MeasureTheory.hilbertTransform (intervalIndicatorL2 a b)) := by
              rw [MeasureTheory.inner_testFunctionToLpComplex]
              exact integral_congr_ae (.of_forall fun x ↦ by
                change ((g x : ℝ) : ℂ) * (((βn n x : ℝ) : ℂ) * _) = _ * ((g x * βn n x : ℝ) : ℂ)
                push_cast; ring)
            rw [h1, ← ContinuousLinearMap.adjoint_inner_left, MeasureTheory.hilbertTransform_def,
              TauCeti.adjoint_rieszTransform, neg_apply, inner_neg_left,
              ← MeasureTheory.hilbertTransform_def]
            congr 1; rw [L2.inner_def, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae ?_
            filter_upwards [ae_hilbertTransform_testFunction_eq ψ,
              coeFn_intervalIndicatorL2 a b] with x hx1 hx2
            rw [RCLike.inner_apply, hx1, hx2, Complex.conj_ofReal]
            by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
          have hpair2 : ∫ x : ℝ, g x • ((βn n x : ℂ) *
              ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ)) =
              ∫ x in Set.Icc a b,
                ((ψ x * (Real.pi⁻¹ * Real.log (|x - a| / |x - b|)) : ℝ) : ℂ) := by
            rw [← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
            · have hx_cc : x ∈ Set.Icc a b := by
                have h1 := (hψ_supp hx).1; have h2 := (hψ_supp hx).2; have hδ := hδn_pos n
                exact ⟨by linarith, by linarith⟩
              rw [indicator_of_mem hx_cc]
              change ((g x : ℝ) : ℂ) * (((βn n x : ℝ) : ℂ) * _) =
                (((g x * βn n x) * _ : ℝ) : ℂ)
              push_cast; ring
            · have hx0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (f := (ψ : ℝ → ℝ)) hx
              have hx0' : g x * βn n x = 0 := hx0
              rcases mul_eq_zero.mp hx0' with h0 | h0 <;>
                by_cases hxcc : x ∈ Set.Icc a b <;> simp [hx0, h0, hxcc]
          have hint_g1 : Integrable (fun x : ℝ ↦ g x • ((βn n x : ℂ) *
              MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x)) volume := by
            have hmem := (Lp.memLp
              (MeasureTheory.hilbertTransform (intervalIndicatorL2 a b))).locallyIntegrable
              (by norm_num)
            have h1 := hmem.integrable_smul_left_of_hasCompactSupport
              (hg.continuous.mul (βn n).continuous) hψ_cs
            exact h1.congr (.of_forall fun x ↦ by
              simp only [Pi.mul_apply, Complex.real_smul, Complex.ofReal_mul]; ring)
          have hint_g2 : Integrable (fun x : ℝ ↦ g x • ((βn n x : ℂ) *
              ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ))) volume := by
            rw [show (fun x : ℝ ↦ g x • ((βn n x : ℂ) *
                ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ))) =
                fun x : ℝ ↦ ((g x * βn n x : ℝ) : ℂ) * (Ln x : ℂ) from funext fun x ↦ by
              rw [Complex.real_smul, hβn_eq_Ln x]; push_cast; ring]
            exact ((Complex.continuous_ofReal.comp (hg.continuous.mul (βn n).continuous)).mul
              (Complex.continuous_ofReal.comp hLn_cont)).integrable_of_hasCompactSupport
              ((hψ_cs.comp_left Complex.ofReal_zero).mul_right)
          rw [show (fun x : ℝ ↦ g x • ((βn n x : ℂ) *
              (MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x -
                ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ)))) =
              fun x : ℝ ↦ g x • ((βn n x : ℂ) *
                MeasureTheory.hilbertTransform (intervalIndicatorL2 a b) x) -
              g x • ((βn n x : ℂ) *
                ((Real.pi⁻¹ * Real.log (|x - a| / |x - b|) : ℝ) : ℂ)) from
              funext fun x ↦ by rw [mul_sub, smul_sub],
            integral_sub hint_g1 hint_g2, hpair1, hpair2]
          have h1c : ∫ x in Set.Icc a b, (hilbertSmoothApply ψ x : ℂ) =
              Complex.ofRealCLM (∫ x in a..b, hilbertSmoothApply ψ x) := by
            rw [intervalIntegral.integral_of_le hlt.le,
              ← MeasureTheory.integral_Icc_eq_integral_Ioc]
            exact Complex.ofRealCLM.integral_comp_comm
              ((continuous_hilbertSmoothApply ψ).continuousOn.integrableOn_Icc)
          have h2c : ∫ x in Set.Icc a b,
              ((ψ x * (Real.pi⁻¹ * Real.log (|x - a| / |x - b|)) : ℝ) : ℂ) =
              Complex.ofRealCLM (∫ x in a..b,
                ψ x * (Real.pi⁻¹ * Real.log (|x - a| / |x - b|))) := by
            rw [intervalIntegral.integral_of_le hlt.le,
              ← MeasureTheory.integral_Icc_eq_integral_Ioc]
            refine Complex.ofRealCLM.integral_comp_comm ?_
            have hcont_prod :
                ContinuousOn (fun x : ℝ ↦ ψ x * (Real.pi⁻¹ * Real.log (|x - a| / |x - b|)))
                  (Set.Icc a b) :=
              (ψ.continuous.mul hLn_cont).continuousOn.congr fun x _ ↦ by
                dsimp only [Pi.mul_apply]
                by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
                · obtain ⟨hxa, hxb⟩ := hβn_supp n (tsupport_mul_subset_right hx)
                  have hδ := hδn_pos n
                  have ha_abs : |x - a| = x - a := abs_of_pos (by linarith)
                  have hb_abs : |x - b| = b - x := by rw [abs_sub_comm, abs_of_pos (by linarith)]
                  dsimp [Ln]
                  rw [max_eq_right (by linarith [ha_abs]), max_eq_right (by linarith [hb_abs])]
                · simp [image_eq_zero_of_notMem_tsupport hx]
            exact hcont_prod.integrableOn_Icc
          rw [h1c, h2c]
          change -(((∫ x in a..b, hilbertSmoothApply ψ x : ℝ) : ℂ)) -
            (((∫ x in a..b, ψ x * (Real.pi⁻¹ * Real.log (|x - a| / |x - b|)) : ℝ) : ℂ)) = 0
          rw [integral_hilbertSmoothApply_Icc hlt ψ (hδn_pos n) hψ_supp]; push_cast; ring
      filter_upwards [ae_all_iff.mpr hae_n] with x hx hmem
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (2 * min (x - a) (b - x)))
      have hmin_pos : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)
      have h2δ_lt : 2 * δn n < min (x - a) (b - x) := by
        dsimp [δn]; have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 := (div_lt_iff₀ (by positivity)).mp hn
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      have hβ1 : βn n x = 1 := (βn n).one_of_mem_closedBall (Metric.mem_closedBall.mpr <| by
        rw [Real.dist_eq, abs_le]; dsimp [βn]
        constructor <;> linarith [min_le_left (x - a) (b - x), min_le_right (x - a) (b - x)])
      have hxn := hx n
      rw [hβ1, Complex.ofReal_one, one_mul, sub_eq_zero] at hxn; exact hxn
    filter_upwards [hilbertTransform_indicator_Icc_outside a b hab, hinside] with x hout hin hne
    by_cases hcc : x ∈ Set.Icc a b
    · exact hin ⟨lt_of_le_of_ne hcc.1 fun h ↦ hne (Or.inl h.symm),
        lt_of_le_of_ne hcc.2 fun h ↦ hne (Or.inr h)⟩
    · exact hout hcc

/-! ### 2. Distributional First Calderón Commutator, Kernel Representation, and Weak Boundedness -/

private lemma memLp_mulLip (A : ℝ → ℝ) (hA : Continuous A) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemLp (fun x : ℝ ↦ ((A x * φ x : ℝ) : ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp (hA.mul φ.continuous)).memLp_of_hasCompactSupport
    ((φ.hasCompactSupport.mul_left).comp_left Complex.ofReal_zero)

private noncomputable def mulLipToLp (A : ℝ → ℝ) (hA : Continuous A) :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  let L : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun φ := (memLp_mulLip A hA φ).toLp (fun x : ℝ ↦ ((A x * φ x : ℝ) : ℂ))
      map_add' φ ψ := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (by ext x; simp [mul_add]))
      map_smul' r φ := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (by ext x; simp [Complex.real_smul]; ring)) }
  have hmass : Distribution.HasLocallyFiniteMass
      (fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦
        (memLp_mulLip A hA φ).toLp (fun x : ℝ ↦ ((A x * φ x : ℝ) : ℂ))) := by
    refine Distribution.hasLocallyFiniteMass_def.2 fun K hK _ ↦ ?_
    obtain ⟨M_A, hM_A⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
    set M₀ : ℝ := max M_A 0
    refine ⟨M₀ * (volume K ^ (2⁻¹ : ℝ)).toReal,
      mul_nonneg (le_max_right M_A 0) ENNReal.toReal_nonneg, fun φ hφK ↦ ?_⟩
    set S₀ : ℝ := ‖(φ : BoundedContinuousFunction ℝ ℝ)‖
    have hS₀_nn : 0 ≤ S₀ := norm_nonneg _
    set B : ℝ := M₀ * S₀
    have hB_nn : 0 ≤ B := mul_nonneg (le_max_right M_A 0) hS₀_nn
    have hsq : ‖(memLp_mulLip A hA φ).toLp (fun x : ℝ ↦ ((A x * φ x : ℝ) : ℂ))‖ ^ 2 ≤
        (M₀ * (volume K ^ (2⁻¹ : ℝ)).toReal * S₀) ^ 2 := by
      rw [MeasureTheory.MemLp.norm_toLp_sq]
      have hdom : Integrable (K.indicator (fun _ : ℝ ↦ B ^ 2)) volume :=
        (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_ne_top)
      calc ∫ x : ℝ, ‖((A x * φ x : ℝ) : ℂ)‖ ^ 2
          ≤ ∫ x : ℝ, K.indicator (fun _ : ℝ ↦ B ^ 2) x := by
            refine integral_mono (((Complex.continuous_ofReal.comp
              (hA.mul φ.continuous)).norm.pow 2).integrable_of_hasCompactSupport
              (((φ.hasCompactSupport.mul_left).comp_left
                Complex.ofReal_zero).norm.comp_left (zero_pow two_ne_zero)))
              hdom fun x ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
            by_cases hxK : x ∈ K
            · rw [indicator_of_mem hxK]
              have hφ_le : |φ x| ≤ S₀ := by
                simpa [Real.norm_eq_abs] using
                  BoundedContinuousFunction.norm_coe_le_norm
                    (φ : BoundedContinuousFunction ℝ ℝ) x
              have hle : |A x| * |φ x| ≤ B :=
                mul_le_mul ((hM_A x hxK).trans (le_max_left M_A 0)) hφ_le
                  (abs_nonneg _) (le_max_right M_A 0)
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg hB_nn]; exact hle)
            · rw [indicator_of_notMem hxK,
                image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hφK hm),
                abs_zero, mul_zero, sq, zero_mul]
        _ = B ^ 2 * volume.real K := by
            rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_comm]
        _ = (M₀ * (volume K ^ (2⁻¹ : ℝ)).toReal * S₀) ^ 2 := by
            have hvol_eq : volume.real K = ((volume K ^ (2⁻¹ : ℝ)).toReal) ^ 2 := by
              rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
              norm_num [Measure.real]
            rw [hvol_eq]; dsimp [B]; ring
    calc ‖(memLp_mulLip A hA φ).toLp (fun x : ℝ ↦ ((A x * φ x : ℝ) : ℂ))‖
        = Real.sqrt (‖(memLp_mulLip A hA φ).toLp (fun x : ℝ ↦ ((A x * φ x : ℝ) : ℂ))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((M₀ * (volume K ^ (2⁻¹ : ℝ)).toReal * S₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = M₀ * (volume K ^ (2⁻¹ : ℝ)).toReal * S₀ :=
          Real.sqrt_sq (mul_nonneg (mul_nonneg (le_max_right M_A 0) ENNReal.toReal_nonneg) hS₀_nn)
  ⟨L, Distribution.HasLocallyFiniteMass.continuous hmass⟩

private lemma coeFn_mulLipToLp (A : ℝ → ℝ) (hA : Continuous A) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (mulLipToLp A hA φ : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ ((A x * φ x : ℝ) : ℂ) :=
  (memLp_mulLip A hA φ).coeFn_toLp

private lemma norm_mulLipToLp_sq (A : ℝ → ℝ) (hA : Continuous A) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ‖mulLipToLp A hA φ‖ ^ 2 = ∫ x : ℝ, ‖((A x * φ x : ℝ) : ℂ)‖ ^ 2 :=
  MeasureTheory.MemLp.norm_toLp_sq (memLp_mulLip A hA φ)

private lemma lineDeriv_apply_eq_deriv (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : 𝓓((⊤ : Opens ℝ), ℝ)) x = deriv (φ : ℝ → ℝ) x :=
  TestFunction.lineDerivOp_one_apply_eq_deriv φ x

/-- Support inclusion for the first derivative of a real test function. -/
theorem lineDeriv_tsupport_subset (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    tsupport ((TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) ⊆
      tsupport (φ : ℝ → ℝ) := fun _ hz ↦
  tsupport_deriv_subset (by
    rwa [show deriv (φ : ℝ → ℝ) =
      ((TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) from
        funext fun w ↦ (lineDeriv_apply_eq_deriv φ w).symm])

private noncomputable def hilbertLineDerivToLp :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (MeasureTheory.hilbertTransform.restrictScalars ℝ).comp
    (MeasureTheory.testFunctionToLpComplex.comp
      (TestFunction.lineDerivCLM ℝ (1 : ℝ) :
        𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ)))

private lemma ae_hilbertLineDerivToLp (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (hilbertLineDerivToLp φ : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x : ℂ) :=
  ae_hilbertTransform_testFunction_eq (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ)

private lemma norm_hilbertLineDerivToLp (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ‖hilbertLineDerivToLp φ‖ =
      ‖MeasureTheory.testFunctionToLpComplex (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ)‖ :=
  MeasureTheory.norm_hilbertTransform_apply _

/-- Canonical **distributional first Calderón commutator**
$\mathcal{C}_A : \mathcal{D}(\top, \mathbb{R}) \toL[\mathbb{R}] \mathcal{D}'(\top, \mathbb{C})$
defined via the antisymmetric integration-by-parts pairing
$$\langle \mathcal{C}_A \varphi, \psi \rangle =
  \int_{\mathbb{R}} A(x)\bigl(\varphi(x) H(\psi')(x) - H(\varphi')(x)\psi(x)\bigr)\,dx.$$ -/
noncomputable def calderonCommutatorDistOp (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
  let mA := mulLipToLp A hA.continuous
  let Hd := hilbertLineDerivToLp
  let B : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
    { toFun φ :=
        { toFun ψ := inner ℂ (mA φ) (Hd ψ) - inner ℂ (mA ψ) (Hd φ)
          map_add' ψ₁ ψ₂ := by
            simp only [map_add, inner_add_right, inner_add_left]; ring
          map_smul' r ψ := by
            simp only [map_smul, RingHom.id_apply, ← algebraMap_smul ℂ r,
              inner_smul_real_right, inner_smul_real_left, smul_eq_mul]; ring
          cont := (continuous_const.inner Hd.continuous).sub
            (mA.continuous.inner continuous_const) }
      map_add' φ₁ φ₂ := ContinuousLinearMap.ext fun ψ ↦ by
        change inner ℂ (mA (φ₁ + φ₂)) (Hd ψ) - inner ℂ (mA ψ) (Hd (φ₁ + φ₂)) =
          (inner ℂ (mA φ₁) (Hd ψ) - inner ℂ (mA ψ) (Hd φ₁)) +
          (inner ℂ (mA φ₂) (Hd ψ) - inner ℂ (mA ψ) (Hd φ₂))
        simp only [map_add, inner_add_left, inner_add_right]; ring
      map_smul' r φ := ContinuousLinearMap.ext fun ψ ↦ by
        change inner ℂ (mA (r • φ)) (Hd ψ) - inner ℂ (mA ψ) (Hd (r • φ)) =
          r • (inner ℂ (mA φ) (Hd ψ) - inner ℂ (mA ψ) (Hd φ))
        simp only [map_smul, ← algebraMap_smul ℂ r, inner_smul_real_left,
          inner_smul_real_right, smul_eq_mul]; ring }
  ⟨B, UniformConvergenceCLM.continuous_of_continuous_uncurry (𝔖 := {S | IsCompact S})
    (fun _ hs ↦ hs.isVonNBounded ℝ) B
    (((mA.continuous.comp continuous_fst).inner (Hd.continuous.comp continuous_snd)).sub
      ((mA.continuous.comp continuous_snd).inner (Hd.continuous.comp continuous_fst)))⟩

private lemma calderonCommutatorDistOp_eq_inner (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    calderonCommutatorDistOp A hA φ ψ =
      inner ℂ (mulLipToLp A hA.continuous φ) (hilbertLineDerivToLp ψ) -
        inner ℂ (mulLipToLp A hA.continuous ψ) (hilbertLineDerivToLp φ) :=
  rfl

/-- Definitional unfolding of `calderonCommutatorDistOp A hA` as an integral pairing. -/
theorem calderonCommutatorDistOp_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    calderonCommutatorDistOp A hA φ ψ =
      ∫ x : ℝ, (A x : ℂ) *
        ((φ x : ℂ) * (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) x : ℂ) -
          (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x : ℂ) * (ψ x : ℂ)) := by
  rw [calderonCommutatorDistOp_eq_inner, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulLipToLp A hA.continuous φ, coeFn_mulLipToLp A hA.continuous ψ,
    ae_hilbertLineDerivToLp φ, ae_hilbertLineDerivToLp ψ] with x h1 h2 h3 h4
  rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, h3, h4,
    Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast; ring

/-- Explicit integral formula for `calderonCommutatorDistOp A hA φ ψ`. -/
theorem calderonCommutatorDistOp_apply (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    calderonCommutatorDistOp A hA φ ψ =
      ∫ x : ℝ, (A x : ℂ) *
        ((φ x : ℂ) * (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) x : ℂ) -
          (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x : ℂ) * (ψ x : ℂ)) :=
  calderonCommutatorDistOp_def A hA φ ψ

/-- Antisymmetry of the distributional first Calderón commutator:
$\langle \mathcal{C}_A \varphi, \psi \rangle = -\langle \mathcal{C}_A \psi, \varphi \rangle$. -/
theorem calderonCommutatorDistOp_antisymm (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    calderonCommutatorDistOp A hA φ ψ = -calderonCommutatorDistOp A hA ψ φ := by
  rw [calderonCommutatorDistOp_eq_inner, calderonCommutatorDistOp_eq_inner, neg_sub]

/-- Off-support integration-by-parts identity relating $\int \eta'(y)/(x - y) \, dy$ and
$-\int \eta(y)/(x - y)^2 \, dy$. -/
theorem integral_lineDeriv_div_sub_eq_neg_integral_div_sq
    (η : 𝓓((⊤ : Opens ℝ), ℝ)) {x : ℝ} (hx : x ∉ tsupport (η : ℝ → ℝ)) :
    ∫ y : ℝ, (TestFunction.lineDerivCLM ℝ (1 : ℝ) η : 𝓓((⊤ : Opens ℝ), ℝ)) y / (x - y) =
      -∫ y : ℝ, η y / (x - y) ^ 2 := by
  let dη : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) η
  change ∫ y : ℝ, dη y / (x - y) = -∫ y : ℝ, η y / (x - y) ^ 2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport (η : ℝ → ℝ)).isOpen_compl.mem_nhds hx)
  obtain ⟨_, _, R, _, _, hR, hsupp, _, _⟩ := exists_sup_and_lip_testFunction η
  set M : ℝ := R + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hη_van_M : ∀ y : ℝ, M ≤ |y| → η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (hsupp hm); rw [Real.norm_eq_abs] at this
      dsimp [M] at hy; linarith
  have hdη_van_M : ∀ y : ℝ, M ≤ |y| → dη y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (hsupp (lineDeriv_tsupport_subset η hm))
      rw [Real.norm_eq_abs] at this; dsimp [M] at hy; linarith
  let g : ℝ → ℝ := fun y ↦ η y / (x - y)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (dη y / (x - y) + η y / (x - y) ^ 2) y := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x (δ / 2)
    · have hy_ball : y ∈ Metric.ball x δ := Metric.ball_subset_ball (by linarith) hy
      have hη_loc : (η : ℝ → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ hball hz hm
      have hg_loc : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hη_loc.mono fun z hz ↦ by simp [g, hz]
      have hd_zero : deriv (η : ℝ → ℝ) y = 0 := by rw [hη_loc.deriv_eq]; simp
      have hη_zero : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hball hy_ball hm
      have hdη_zero : dη y = 0 := (lineDeriv_apply_eq_deriv η y).trans hd_zero
      rw [hdη_zero, hη_zero, zero_div, zero_div, add_zero]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hg_loc
    · have hne : x - y ≠ 0 := fun heq ↦ hy (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, sub_eq_zero.mp heq, sub_self, abs_zero]
        positivity)
      have hd1 : HasDerivAt (η : ℝ → ℝ) (dη y) y := by
        rw [lineDeriv_apply_eq_deriv η y]
        exact (η.contDiff.differentiable (by simp) y).hasDerivAt
      have hd2 : HasDerivAt (fun z : ℝ ↦ x - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub x
      convert hd1.div hd2 hne using 1
      field_simp [hne]; ring
  have hcont_f : Continuous fun y : ℝ ↦ dη y / (x - y) + η y / (x - y) ^ 2 := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ Metric.ball x (δ / 2)
    · have hy_ball : y ∈ Metric.ball x δ := Metric.ball_subset_ball (by linarith) hy
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
      have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hball hz hm
      have hη_ev : (η : ℝ → ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ hball hw hm
      have hdz : dη z = 0 := by rw [lineDeriv_apply_eq_deriv η z, hη_ev.deriv_eq]; simp
      simp [hηz, hdz]
    · have hne : x - y ≠ 0 := fun heq ↦ hy (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, sub_eq_zero.mp heq, sub_self, abs_zero]
        positivity)
      exact ((dη.continuous.continuousAt.div (continuousAt_const.sub continuousAt_id) hne).add
        (η.continuous.continuousAt.div
          ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 hne)))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hg_deriv y) (hcont_f.intervalIntegrable (-M) M)
  have hgM : g M = 0 := by dsimp [g]; rw [hη_van_M M (le_abs_self M), zero_div]
  have hgmM : g (-M) = 0 := by
    dsimp [g]; rw [hη_van_M (-M) (by rw [abs_neg]; exact le_abs_self M), zero_div]
  rw [hgM, hgmM, sub_self] at hibp
  have hint1 : Integrable (fun y : ℝ ↦ dη y / (x - y)) volume := by
    have hcont1 : Continuous (fun y : ℝ ↦ dη y / (x - y)) := by
      rw [continuous_iff_continuousAt]; intro y
      by_cases hy : y ∈ Metric.ball x (δ / 2)
      · have hy_ball : y ∈ Metric.ball x δ := Metric.ball_subset_ball (by linarith) hy
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
        have hη_ev : (η : ℝ → ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hball hw hm
        have hdz : dη z = 0 := by rw [lineDeriv_apply_eq_deriv η z, hη_ev.deriv_eq]; simp
        simp [hdz]
      · have hne : x - y ≠ 0 := fun heq ↦ hy (by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, sub_eq_zero.mp heq, sub_self, abs_zero]
          positivity)
        exact dη.continuous.continuousAt.div (continuousAt_const.sub continuousAt_id) hne
    rw [show (fun y : ℝ ↦ dη y / (x - y)) = fun y : ℝ ↦ dη y * (x - y)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _] at hcont1 ⊢
    exact hcont1.integrable_of_hasCompactSupport dη.hasCompactSupport.mul_right
  have hint2 : Integrable (fun y : ℝ ↦ η y / (x - y) ^ 2) volume := by
    have hcont2 : Continuous (fun y : ℝ ↦ η y / (x - y) ^ 2) := by
      rw [continuous_iff_continuousAt]; intro y
      by_cases hy : y ∈ Metric.ball x (δ / 2)
      · have hy_ball : y ∈ Metric.ball x δ := Metric.ball_subset_ball (by linarith) hy
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hball hz hm]
      · have hne : x - y ≠ 0 := fun heq ↦ hy (by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, sub_eq_zero.mp heq, sub_self, abs_zero]
          positivity)
        exact η.continuous.continuousAt.div
          ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 hne)
    rw [show (fun y : ℝ ↦ η y / (x - y) ^ 2) = fun y : ℝ ↦ η y * ((x - y) ^ 2)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _] at hcont2 ⊢
    exact hcont2.integrable_of_hasCompactSupport η.hasCompactSupport.mul_right
  have hfull : ∫ y : ℝ, (dη y / (x - y) + η y / (x - y) ^ 2) = 0 := by
    have heq : (fun y : ℝ ↦ dη y / (x - y) + η y / (x - y) ^ 2) =
        (Set.Ioc (-M) M).indicator (fun y : ℝ ↦ dη y / (x - y) + η y / (x - y) ^ 2) := by
      ext y; by_cases hy : y ∈ Set.Ioc (-M) M
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have habs : M ≤ |y| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hdη_van_M y habs, hη_van_M y habs, zero_div, zero_div, add_zero]
    rw [heq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact hibp
  rw [integral_add hint1 hint2] at hfull
  linarith

/-- Off-diagonal kernel representation of `calderonCommutatorDistOp A hA` by
`calderonCommutatorKernel A`: when $\mathrm{supp}\,\varphi \cap \mathrm{supp}\,\psi = \emptyset$,
$$\langle \mathcal{C}_A \varphi, \psi \rangle =
  \int_{\mathbb{R}} \int_{\mathbb{R}} K_A(x, y)\,\varphi(y)\,\psi(x)\,dy\,dx.$$ -/
theorem hasOffDiagonalKernelRep_calderonCommutatorDistOp (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    MeasureTheory.HasOffDiagonalKernelRep (calderonCommutatorDistOp A hA)
      (calderonCommutatorKernel A) := by
  intro φ ψ hdisj
  rcases Set.eq_empty_or_nonempty (tsupport (φ : ℝ → ℝ)) with hφ0 | hφne
  · have hφ_zero : φ = 0 := DFunLike.ext _ _ fun x ↦
      image_eq_zero_of_notMem_tsupport (hφ0 ▸ Set.notMem_empty x)
    subst hφ_zero; simp
  rcases Set.eq_empty_or_nonempty (tsupport (ψ : ℝ → ℝ)) with hψ0 | hψne
  · have hψ_zero : ψ = 0 := DFunLike.ext _ _ fun x ↦
      image_eq_zero_of_notMem_tsupport (hψ0 ▸ Set.notMem_empty x)
    subst hψ_zero; simp
  obtain ⟨⟨x_m, y_m⟩, hmem_m, hmin_m⟩ :=
    (ψ.hasCompactSupport.isCompact.prod φ.hasCompactSupport.isCompact).exists_isMinOn
      (hψne.prod hφne) (continuous_fst.dist continuous_snd).continuousOn
  set δ : ℝ := dist x_m y_m
  have hδ : 0 < δ := dist_pos.mpr fun heq ↦
    Set.disjoint_left.mp hdisj hmem_m.2 (heq ▸ hmem_m.1)
  have hdist_ge : ∀ x ∈ tsupport (ψ : ℝ → ℝ), ∀ y ∈ tsupport (φ : ℝ → ℝ), δ ≤ |x - y| :=
    fun x hx y hy ↦ by
      have hle : dist x_m y_m ≤ dist x y := hmin_m (Set.mk_mem_prod hx hy)
      dsimp only [δ]; simpa only [Real.dist_eq] using hle
  let dφ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  have hterm1_pt : ∀ x : ℝ,
      (A x : ℂ) * ((φ x : ℂ) * (hilbertSmoothApply dψ x : ℂ)) =
      ∫ y : ℝ, -(((Real.pi⁻¹ * (A x * φ x * ψ y / (x - y) ^ 2) : ℝ) : ℂ)) := fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
    · have hx_not : x ∉ tsupport (dψ : ℝ → ℝ) := fun hm ↦
        Set.disjoint_left.mp hdisj hx (lineDeriv_tsupport_subset ψ hm)
      rw [hilbertSmoothApply_eq_integral_of_notMem_tsupport dψ hx_not,
        integral_lineDeriv_div_sub_eq_neg_integral_div_sq ψ fun hm ↦
          Set.disjoint_left.mp hdisj hx hm]
      have hint_sub : Integrable (fun y : ℝ ↦ ψ y / (x - y) ^ 2) volume := by
        refine ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.mul_const
          (δ ^ 2)⁻¹).mono'
          ((ψ.continuous.measurable.div
            (((continuous_const (y := x)).sub
              continuous_id).pow 2).measurable).aestronglyMeasurable)
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_div, abs_pow]
        by_cases hy : y ∈ tsupport (ψ : ℝ → ℝ)
        · rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le
              (by rw [abs_sub_comm]; exact hdist_ge y hy x hx) 2)) (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hy]
      have hclm := Complex.ofRealCLM.integral_comp_comm hint_sub
      simp only [Complex.ofRealCLM_apply] at hclm
      push_cast
      rw [← hclm, ← integral_neg, ← integral_const_mul (r := (Real.pi⁻¹ : ℂ)),
        ← mul_assoc, ← integral_const_mul (r := (A x * φ x : ℂ))]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      push_cast; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hterm2_pt : ∀ x : ℝ,
      (A x : ℂ) * ((hilbertSmoothApply dφ x : ℂ) * (ψ x : ℂ)) =
      ∫ y : ℝ, -(((Real.pi⁻¹ * (A x * φ y * ψ x / (x - y) ^ 2) : ℝ) : ℂ)) := fun x ↦ by
    by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hx_not : x ∉ tsupport (dφ : ℝ → ℝ) := fun hm ↦
        Set.disjoint_left.mp hdisj (lineDeriv_tsupport_subset φ hm) hx
      rw [hilbertSmoothApply_eq_integral_of_notMem_tsupport dφ hx_not,
        integral_lineDeriv_div_sub_eq_neg_integral_div_sq φ fun hm ↦
          Set.disjoint_left.mp hdisj hm hx]
      have hint_sub : Integrable (fun y : ℝ ↦ φ y / (x - y) ^ 2) volume := by
        refine ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_const
          (δ ^ 2)⁻¹).mono'
          ((φ.continuous.measurable.div
            (((continuous_const (y := x)).sub
              continuous_id).pow 2).measurable).aestronglyMeasurable)
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_div, abs_pow]
        by_cases hy : y ∈ tsupport (φ : ℝ → ℝ)
        · rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (hdist_ge x hx y hy) 2))
            (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hy]
      have hclm := Complex.ofRealCLM.integral_comp_comm hint_sub
      simp only [Complex.ofRealCLM_apply] at hclm
      push_cast
      rw [← hclm, ← integral_neg, ← integral_const_mul (r := (Real.pi⁻¹ : ℂ)),
        ← integral_mul_const (r := (ψ x : ℂ)), ← integral_const_mul (r := (A x : ℂ))]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      push_cast; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_prod1 : Integrable (fun p : ℝ × ℝ ↦
      -(((Real.pi⁻¹ * (A p.1 * φ p.1 * ψ p.2 / (p.1 - p.2) ^ 2) : ℝ) : ℂ)))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (Real.pi⁻¹ * (δ ^ 2)⁻¹) * (‖A p.1 * φ p.1‖ * ‖ψ p.2‖)) (volume.prod volume) :=
      (((hA.continuous.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left).norm.mul_prod
        (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm).const_mul _
    have hmeas1 : Measurable fun p : ℝ × ℝ ↦
        -(((Real.pi⁻¹ * (A p.1 * φ p.1 * ψ p.2 / (p.1 - p.2) ^ 2) : ℝ) : ℂ)) :=
      Measurable.neg (Complex.measurable_ofReal.comp
        ((((((hA.continuous.comp continuous_fst).mul
          (φ.continuous.comp continuous_fst)).mul
          (ψ.continuous.comp continuous_snd)).measurable.div
          ((continuous_fst.sub continuous_snd).pow 2).measurable)).const_mul Real.pi⁻¹))
    refine hdom.mono' hmeas1.aestronglyMeasurable (.of_forall fun ⟨x, y⟩ ↦ ?_)
    dsimp only
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul Real.pi⁻¹ _, abs_of_pos (inv_pos.mpr Real.pi_pos),
      abs_div, abs_pow, abs_mul (A x * φ x) (ψ y), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    simp only [Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
    · by_cases hy : y ∈ tsupport (ψ : ℝ → ℝ)
      · rw [div_eq_mul_inv, mul_comm _ (|x - y| ^ 2)⁻¹]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le
            (by rw [abs_sub_comm]; exact hdist_ge y hy x hx) 2)) (by positivity)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_prod2 : Integrable (fun p : ℝ × ℝ ↦
      -(((Real.pi⁻¹ * (A p.1 * φ p.2 * ψ p.1 / (p.1 - p.2) ^ 2) : ℝ) : ℂ)))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (Real.pi⁻¹ * (δ ^ 2)⁻¹) * (‖A p.1 * ψ p.1‖ * ‖φ p.2‖)) (volume.prod volume) :=
      (((hA.continuous.mul ψ.continuous).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_left).norm.mul_prod
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm).const_mul _
    have hmeas2 : Measurable fun p : ℝ × ℝ ↦
        -(((Real.pi⁻¹ * (A p.1 * φ p.2 * ψ p.1 / (p.1 - p.2) ^ 2) : ℝ) : ℂ)) :=
      Measurable.neg (Complex.measurable_ofReal.comp
        ((((((hA.continuous.comp continuous_fst).mul
          (φ.continuous.comp continuous_snd)).mul
          (ψ.continuous.comp continuous_fst)).measurable.div
          ((continuous_fst.sub continuous_snd).pow 2).measurable)).const_mul Real.pi⁻¹))
    refine hdom.mono' hmeas2.aestronglyMeasurable (.of_forall fun ⟨x, y⟩ ↦ ?_)
    dsimp only
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul Real.pi⁻¹ _, abs_of_pos (inv_pos.mpr Real.pi_pos),
      abs_div, abs_pow, abs_mul (A x * φ y) (ψ x), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    simp only [Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
    · by_cases hy : y ∈ tsupport (φ : ℝ → ℝ)
      · calc |A x * φ y| * |ψ x| / |x - y| ^ 2
            = (|x - y| ^ 2)⁻¹ * (|A x * ψ x| * |φ y|) := by
              simp only [abs_mul, div_eq_mul_inv]; ring
          _ ≤ (δ ^ 2)⁻¹ * (|A x * ψ x| * |φ y|) :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (hdist_ge x hx y hy) 2))
                (by positivity)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_swap_left : Integrable (fun x : ℝ ↦
      ∫ y : ℝ, -(((Real.pi⁻¹ * (A y * φ y * ψ x / (y - x) ^ 2) : ℝ) : ℂ))) volume :=
    hint_prod1.swap.integral_prod_left
  have hint2_left : Integrable (fun x : ℝ ↦
      ∫ y : ℝ, -(((Real.pi⁻¹ * (A x * φ y * ψ x / (x - y) ^ 2) : ℝ) : ℂ))) volume :=
    hint_prod2.integral_prod_left
  rw [calderonCommutatorDistOp_apply,
    show (fun x : ℝ ↦ (A x : ℂ) * ((φ x : ℂ) * (hilbertSmoothApply dψ x : ℂ) -
        (hilbertSmoothApply dφ x : ℂ) * (ψ x : ℂ))) =
      fun x : ℝ ↦ (A x : ℂ) * ((φ x : ℂ) * (hilbertSmoothApply dψ x : ℂ)) -
        (A x : ℂ) * ((hilbertSmoothApply dφ x : ℂ) * (ψ x : ℂ)) from
      funext fun x ↦ mul_sub _ _ _]
  simp_rw [hterm1_pt, hterm2_pt]
  rw [integral_sub hint_prod1.integral_prod_left hint_prod2.integral_prod_left,
    integral_integral_swap hint_prod1]
  change (∫ x : ℝ, ∫ y : ℝ, -(((Real.pi⁻¹ * (A y * φ y * ψ x / (y - x) ^ 2) : ℝ) : ℂ))) -
      (∫ x : ℝ, ∫ y : ℝ, -(((Real.pi⁻¹ * (A x * φ y * ψ x / (x - y) ^ 2) : ℝ) : ℂ))) = _
  rw [← integral_sub hint_swap_left hint2_left]
  refine integral_congr_ae ?_
  filter_upwards [hint_prod1.swap.prod_right_ae, hint_prod2.prod_right_ae] with x hi1x hi2x
  dsimp only [Function.comp_def, Prod.swap] at hi1x
  change (∫ y : ℝ, -(((Real.pi⁻¹ * (A y * φ y * ψ x / (y - x) ^ 2) : ℝ) : ℂ))) -
      (∫ y : ℝ, -(((Real.pi⁻¹ * (A x * φ y * ψ x / (x - y) ^ 2) : ℝ) : ℂ))) = _
  rw [← integral_sub hi1x hi2x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [calderonCommutatorKernel_apply]
  have hsq : (y - x) ^ 2 = (x - y) ^ 2 := by ring
  rw [hsq]; push_cast; ring

private lemma inner_testFunction_hilbertLineDeriv_symm (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    inner ℂ (MeasureTheory.testFunctionToLpComplex φ) (hilbertLineDerivToLp ψ) =
      inner ℂ (MeasureTheory.testFunctionToLpComplex ψ) (hilbertLineDerivToLp φ) := by
  let dφ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  have h1 : inner ℂ (MeasureTheory.testFunctionToLpComplex φ) (hilbertLineDerivToLp ψ) =
      -∫ x : ℝ, ((hilbertSmoothApply φ x * dψ x : ℝ) : ℂ) := by
    change inner ℂ (MeasureTheory.testFunctionToLpComplex φ)
        (MeasureTheory.hilbertTransform (MeasureTheory.testFunctionToLpComplex dψ)) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, MeasureTheory.hilbertTransform_def,
      TauCeti.adjoint_rieszTransform, neg_apply, inner_neg_left,
      ← MeasureTheory.hilbertTransform_def, L2.inner_def, neg_inj]
    refine integral_congr_ae ?_
    filter_upwards [ae_hilbertTransform_testFunction_eq φ,
      MeasureTheory.coeFn_testFunctionToLpComplex dψ] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have h2 : inner ℂ (MeasureTheory.testFunctionToLpComplex ψ) (hilbertLineDerivToLp φ) =
      ∫ x : ℝ, ((hilbertSmoothApply dφ x * ψ x : ℝ) : ℂ) := by
    change inner ℂ (MeasureTheory.testFunctionToLpComplex ψ)
        (MeasureTheory.hilbertTransform (MeasureTheory.testFunctionToLpComplex dφ)) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.coeFn_testFunctionToLpComplex ψ,
      ae_hilbertTransform_testFunction_eq dφ] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [h1, h2]
  obtain ⟨_, _, Rφ, _, _, hRφ, hsupp_φ, _, _⟩ := exists_sup_and_lip_testFunction φ
  obtain ⟨_, _, Rψ, _, _, hRψ, hsupp_ψ, _, _⟩ := exists_sup_and_lip_testFunction ψ
  set M : ℝ := Rφ + Rψ + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hψ_van : ∀ x : ℝ, M ≤ |x| → ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (hsupp_ψ hm); rw [Real.norm_eq_abs] at this
      dsimp [M] at hx; linarith
  have hdψ_van : ∀ x : ℝ, M ≤ |x| → dψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (hsupp_ψ (lineDeriv_tsupport_subset ψ hm))
      rw [Real.norm_eq_abs] at this; dsimp [M] at hx; linarith
  have hint_a : Integrable (fun x : ℝ ↦ hilbertSmoothApply φ x * dψ x) volume :=
    ((continuous_hilbertSmoothApply φ).mul dψ.continuous).integrable_of_hasCompactSupport
      dψ.hasCompactSupport.mul_left
  have hint_b : Integrable (fun x : ℝ ↦ hilbertSmoothApply dφ x * ψ x) volume :=
    ((continuous_hilbertSmoothApply dφ).mul ψ.continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -M) (b := M)
    (f := fun x : ℝ ↦ hilbertSmoothApply φ x * ψ x)
    (f' := fun x : ℝ ↦ hilbertSmoothApply dφ x * ψ x + hilbertSmoothApply φ x * dψ x)
    (fun x _ ↦ (hasDerivAt_hilbertSmoothApply φ x).mul (by
      rw [lineDeriv_apply_eq_deriv ψ x]
      exact (ψ.contDiff.differentiable (by simp) x).hasDerivAt))
    ((((continuous_hilbertSmoothApply dφ).mul ψ.continuous).add
      ((continuous_hilbertSmoothApply φ).mul dψ.continuous)).intervalIntegrable (-M) M)
  have hM_zero : hilbertSmoothApply φ M * ψ M = 0 := by rw [hψ_van M (le_abs_self M), mul_zero]
  have hmM_zero : hilbertSmoothApply φ (-M) * ψ (-M) = 0 := by
    rw [hψ_van (-M) (by rw [abs_neg]; exact le_abs_self M), mul_zero]
  rw [hM_zero, hmM_zero, sub_self] at hibp
  have hfull : ∫ x : ℝ, (hilbertSmoothApply dφ x * ψ x + hilbertSmoothApply φ x * dψ x) = 0 := by
    have heq : (fun x : ℝ ↦ hilbertSmoothApply dφ x * ψ x + hilbertSmoothApply φ x * dψ x) =
        (Set.Ioc (-M) M).indicator
          (fun x : ℝ ↦ hilbertSmoothApply dφ x * ψ x + hilbertSmoothApply φ x * dψ x) := by
      ext x; by_cases hx : x ∈ Set.Ioc (-M) M
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have habs : M ≤ |x| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hψ_van x habs, hdψ_van x habs, mul_zero, mul_zero, add_zero]
    rw [heq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact hibp
  rw [integral_add hint_b hint_a] at hfull
  have hreal : (∫ x : ℝ, hilbertSmoothApply φ x * dψ x) =
      -(∫ x : ℝ, hilbertSmoothApply dφ x * ψ x) := by linarith
  have hc1 := Complex.ofRealCLM.integral_comp_comm hint_a
  have hc2 := Complex.ofRealCLM.integral_comp_comm hint_b
  simp only [Complex.ofRealCLM_apply] at hc1 hc2
  rw [hc1, hc2, hreal, Complex.ofReal_neg, neg_neg]

/-- Invariance of `calderonCommutatorDistOp A hA` under subtracting a constant from `A`. -/
theorem calderonCommutatorDistOp_sub_const (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (c : ℝ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    calderonCommutatorDistOp (fun x ↦ A x - c)
      (LipschitzWith.of_dist_le_mul (K := L) fun u v ↦ by
        simpa [Real.dist_eq] using hA.dist_le_mul u v)
      φ ψ = calderonCommutatorDistOp A hA φ ψ := by
  let A₀ : ℝ → ℝ := fun x ↦ A x - c
  have hA₀_cont : Continuous A₀ := hA.continuous.sub continuous_const
  have hsplit : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ),
      mulLipToLp A hA.continuous η =
        mulLipToLp A₀ hA₀_cont η + (c : ℂ) • MeasureTheory.testFunctionToLpComplex η := fun η ↦ by
    apply Lp.ext
    filter_upwards [coeFn_mulLipToLp A hA.continuous η,
      Lp.coeFn_add (mulLipToLp A₀ hA₀_cont η)
        ((c : ℂ) • MeasureTheory.testFunctionToLpComplex η),
      coeFn_mulLipToLp A₀ hA₀_cont η,
      Lp.coeFn_smul (c : ℂ) (MeasureTheory.testFunctionToLpComplex η),
      MeasureTheory.coeFn_testFunctionToLpComplex η] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, smul_eq_mul]
    dsimp [A₀]; push_cast; ring
  rw [calderonCommutatorDistOp_eq_inner, calderonCommutatorDistOp_eq_inner,
    hsplit φ, hsplit ψ, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, inner_testFunction_hilbertLineDeriv_symm φ ψ]
  ring

/-- **Weak Boundedness Property** for `calderonCommutatorDistOp A hA` with order `N = 1` and
constant `C = 4 * L`. -/
theorem hasWeakBoundednessProperty_calderonCommutatorDistOp (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    MeasureTheory.HasWeakBoundednessProperty (calderonCommutatorDistOp A hA) := by
  refine ⟨inferInstance, 4 * L, 1, fun x₀ r hr φ ψ hφ hψ hdφ hdψ ↦ ?_⟩
  let A₀ : ℝ → ℝ := fun x ↦ A x - A x₀
  have hA₀_lip : LipschitzWith L A₀ :=
    LipschitzWith.of_dist_le_mul (K := L) fun u v ↦ by
      dsimp [A₀]; simpa [Real.dist_eq] using hA.dist_le_mul u v
  have hA₀_cont : Continuous A₀ := hA₀_lip.continuous
  have hsub_op : calderonCommutatorDistOp A hA φ ψ =
      inner ℂ (mulLipToLp A₀ hA₀_cont φ) (hilbertLineDerivToLp ψ) -
        inner ℂ (mulLipToLp A₀ hA₀_cont ψ) (hilbertLineDerivToLp φ) := by
    rw [← calderonCommutatorDistOp_sub_const A hA (A x₀) φ ψ]; rfl
  have hnorm_d : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ),
      tsupport (η : ℝ → ℝ) ⊆ Metric.closedBall x₀ r →
      (∀ k ≤ 1, ∀ x : ℝ, ‖iteratedFDeriv ℝ k (η : ℝ → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
      ‖hilbertLineDerivToLp η‖ ≤ Real.sqrt (2 * r⁻¹) := fun η hη hdη ↦ by
    rw [norm_hilbertLineDerivToLp]
    let dη : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) η
    have hsq : ‖MeasureTheory.testFunctionToLpComplex dη‖ ^ 2 ≤ 2 * r⁻¹ := by
      rw [MeasureTheory.norm_testFunctionToLpComplex_sq]
      have hdom : Integrable ((Metric.closedBall x₀ r).indicator (fun _ : ℝ ↦ (r⁻¹) ^ 2)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (isCompact_closedBall x₀ r).measure_lt_top.ne)
      calc ∫ x : ℝ, ‖dη x‖ ^ 2
          ≤ ∫ x : ℝ, (Metric.closedBall x₀ r).indicator (fun _ : ℝ ↦ (r⁻¹) ^ 2) x := by
            refine integral_mono
              (((dη.continuous.norm).pow 2).integrable_of_hasCompactSupport
                (dη.hasCompactSupport.norm.comp_left (zero_pow two_ne_zero))) hdom fun x ↦ ?_
            by_cases hx : x ∈ Metric.closedBall x₀ r
            · rw [indicator_of_mem hx, Real.norm_eq_abs, sq_abs]
              have hd1 : |dη x| ≤ r⁻¹ := by
                have h1 := hdη 1 le_rfl x
                rw [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs,
                  ← lineDeriv_apply_eq_deriv η x, Nat.cast_one, Real.rpow_neg_one] at h1
                exact h1
              exact sq_le_sq.mpr (by rwa [abs_of_nonneg (inv_nonneg.mpr hr.le)])
            · have hx_not : x ∉ tsupport (dη : ℝ → ℝ) :=
                fun hm ↦ hx (hη (lineDeriv_tsupport_subset η hm))
              rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx_not, norm_zero,
                sq, zero_mul]
        _ = 2 * r⁻¹ := by
            rw [integral_indicator_const _ measurableSet_closedBall,
              Real.volume_real_closedBall hr.le, smul_eq_mul]
            field_simp [hr.ne']
    calc ‖MeasureTheory.testFunctionToLpComplex dη‖
        = Real.sqrt (‖MeasureTheory.testFunctionToLpComplex dη‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * r⁻¹) := Real.sqrt_le_sqrt hsq
  have hnorm_m : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ),
      tsupport (η : ℝ → ℝ) ⊆ Metric.closedBall x₀ r →
      (∀ k ≤ 1, ∀ x : ℝ, ‖iteratedFDeriv ℝ k (η : ℝ → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
      ‖mulLipToLp A₀ hA₀_cont η‖ ≤ (L : ℝ) * r * Real.sqrt (2 * r) := fun η hη hdη ↦ by
    have hsq : ‖mulLipToLp A₀ hA₀_cont η‖ ^ 2 ≤ ((L : ℝ) * r) ^ 2 * (2 * r) := by
      rw [norm_mulLipToLp_sq]
      have hdom : Integrable
          ((Metric.closedBall x₀ r).indicator (fun _ : ℝ ↦ ((L : ℝ) * r) ^ 2)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (isCompact_closedBall x₀ r).measure_lt_top.ne)
      calc ∫ x : ℝ, ‖((A₀ x * η x : ℝ) : ℂ)‖ ^ 2
          ≤ ∫ x : ℝ, (Metric.closedBall x₀ r).indicator (fun _ : ℝ ↦ ((L : ℝ) * r) ^ 2) x := by
            refine integral_mono
              (((Complex.continuous_ofReal.comp (hA₀_cont.mul η.continuous)).norm.pow
                2).integrable_of_hasCompactSupport
                (((η.hasCompactSupport.mul_left).comp_left
                  Complex.ofReal_zero).norm.comp_left (zero_pow two_ne_zero)))
              hdom fun x ↦ ?_
            by_cases hx : x ∈ Metric.closedBall x₀ r
            · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have hA_bd : |A₀ x| ≤ (L : ℝ) * r := by
                have hd := hA.dist_le_mul x x₀
                rw [Real.dist_eq, Real.dist_eq] at hd
                have hx_le : |x - x₀| ≤ r := by simpa [Real.dist_eq] using hx
                exact hd.trans (mul_le_mul_of_nonneg_left hx_le L.coe_nonneg)
              have hη_bd : |η x| ≤ 1 := by
                have h0 := hdη 0 (Nat.zero_le 1) x
                rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero,
                  Real.rpow_zero] at h0
                exact h0
              have hprod_le : |A₀ x| * |η x| ≤ (L : ℝ) * r :=
                (mul_le_mul_of_nonneg_left hη_bd (abs_nonneg _)).trans (by simpa using hA_bd)
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
                  abs_of_nonneg (mul_nonneg L.coe_nonneg hr.le)]
                exact hprod_le)
            · rw [indicator_of_notMem hx,
                image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη hm),
                mul_zero, Complex.ofReal_zero, norm_zero, sq, zero_mul]
        _ = ((L : ℝ) * r) ^ 2 * (2 * r) := by
            rw [integral_indicator_const _ measurableSet_closedBall,
              Real.volume_real_closedBall hr.le, smul_eq_mul, mul_comm]
    calc ‖mulLipToLp A₀ hA₀_cont η‖
        = Real.sqrt (‖mulLipToLp A₀ hA₀_cont η‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (((L : ℝ) * r) ^ 2 * (2 * r)) := Real.sqrt_le_sqrt hsq
      _ = (L : ℝ) * r * Real.sqrt (2 * r) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg L.coe_nonneg hr.le)]
  have hprod_bd : ((L : ℝ) * r * Real.sqrt (2 * r)) * Real.sqrt (2 * r⁻¹) = 2 * (L : ℝ) * r := by
    calc ((L : ℝ) * r * Real.sqrt (2 * r)) * Real.sqrt (2 * r⁻¹)
        = (L : ℝ) * r * Real.sqrt ((2 * r) * (2 * r⁻¹)) := by
            rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      _ = (L : ℝ) * r * Real.sqrt (2 ^ 2) := by
            congr 2; field_simp [hr.ne']
      _ = 2 * (L : ℝ) * r := by
            rw [Real.sqrt_sq (by positivity)]; ring
  rw [hsub_op, Module.finrank_self, pow_one, NNReal.coe_mul, NNReal.coe_ofNat]
  calc ‖inner ℂ (mulLipToLp A₀ hA₀_cont φ) (hilbertLineDerivToLp ψ) -
          inner ℂ (mulLipToLp A₀ hA₀_cont ψ) (hilbertLineDerivToLp φ)‖
      ≤ ‖inner ℂ (mulLipToLp A₀ hA₀_cont φ) (hilbertLineDerivToLp ψ)‖ +
          ‖inner ℂ (mulLipToLp A₀ hA₀_cont ψ) (hilbertLineDerivToLp φ)‖ := norm_sub_le _ _
    _ ≤ ‖mulLipToLp A₀ hA₀_cont φ‖ * ‖hilbertLineDerivToLp ψ‖ +
          ‖mulLipToLp A₀ hA₀_cont ψ‖ * ‖hilbertLineDerivToLp φ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ((L : ℝ) * r * Real.sqrt (2 * r)) * Real.sqrt (2 * r⁻¹) +
          ((L : ℝ) * r * Real.sqrt (2 * r)) * Real.sqrt (2 * r⁻¹) :=
        add_le_add
          (mul_le_mul (hnorm_m φ hφ hdφ) (hnorm_d ψ hψ hdψ) (norm_nonneg _) (by positivity))
          (mul_le_mul (hnorm_m ψ hψ hdψ) (hnorm_d φ hφ hdφ) (norm_nonneg _) (by positivity))
    _ = 4 * (L : ℝ) * r := by rw [hprod_bd]; ring

end Papers.arxiv_2308_10887

end
