module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2301_04736.BernoulliMap
public import Papers.arxiv_2301_04736.Convergence
public import Papers.arxiv_2301_04736.Defs
public import Papers.arxiv_2301_04736.Examples
public import Papers.arxiv_2301_04736.MainTheorems
public import Papers.arxiv_2301_04736.SymbolicModels

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Counterexamples for Statement and Proof Discrepancies in `arXiv:2301.04736`

Compiling counterexamples on canonical `[0, 1]` carriers satisfying all standing and local
hypotheses of Jiajie Zheng's paper
*"Twisted recurrence for dynamical systems with exponential decay of correlations"*
(`arXiv:2301.04736`), formalized under standard Lean axioms.

## Main declarations

- **Target radius argument `r_n(x)` vs `r_n(f(x))` (`twistedRecurrenceSetSource`)**:
  - `exists_abs_measureReal_twistedRecurrenceEventSource_sub_gt` (counterexample to the literal
    measure estimate in Section 3 with `B(f(x), r_n(x))`).
  - `exists_twistedRecurrenceSetSource_measure_ne_zero` (counterexample to the literal
    convergence theorem with `B(f(x), r_n(x))`).
  - `exists_twistedRecurrenceSetSource_measure_ne_one` (counterexample to the literal divergence
    theorem with `B(f(x), r_n(x))`).
- **Ahlfors divergence corollary**:
  - `exists_ahlfors_metricRecurrenceSet_eq_zero_of_divergent_M` (showing the literal `M_n` sum
    hypothesis in Corollary 3(2) cannot substitute for `ψ(n)^δ`).
  - `exists_ahlfors_divergent_psi_pow_metricRecurrenceSet_eq_zero` (showing necessity of the
    almost-everywhere support hypothesis `f x ∈ μ.support` on `middleThirdCantorMeasure`).
- **Section 2 exterior-limit extension**:
  - `exists_section2_exterior_limit_extension_not_continuous` (counterexample to continuity and
    Lipschitz regularity of the literal exterior-limit extension on `(1/4, 1/2)`).
- **Section 3 finite-`k` slice indicator**:
  - `approxTargetIndicator_slice_ne_indicator` (showing `F_{n,1}(1/2, 1/2) < 1`, refuting the
    exact characteristic-function identity at finite `k`).

## Source correspondence

- `main.tex`:
  - Section 1 (`thm1`, `thm2`, `cor1`), Section 2 (piecewise extension formula), Section 3
    (event `R_n`, `lemma5`, and slice identity for `F_{n,k}`), Section 4.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Monotone Conjugations of `(restrictIccVolume, betaMapI 2)` -/

section MonotoneConjugate

private def sqMapI (u : I) : I :=
  ⟨(u : ℝ) ^ 2, sq_nonneg _,
    by rw [sq]; exact (mul_le_mul u.2.2 u.2.2 u.2.1 zero_le_one).trans_eq (one_mul 1)⟩

private noncomputable def sqrtMapI (y : I) : I :=
  ⟨Real.sqrt (y : ℝ), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr y.2.2⟩

private lemma coe_sqMapI (u : I) : (sqMapI u : ℝ) = (u : ℝ) ^ 2 := rfl

private lemma coe_sqrtMapI (y : I) : (sqrtMapI y : ℝ) = Real.sqrt (y : ℝ) := rfl

private lemma monotone_sqMapI : Monotone sqMapI := fun u₁ u₂ h ↦ by
  rw [← Subtype.coe_le_coe, coe_sqMapI, coe_sqMapI]
  exact pow_le_pow_left₀ u₁.2.1 (Subtype.coe_le_coe.mpr h) 2

private lemma monotone_sqrtMapI : Monotone sqrtMapI := fun y₁ y₂ h ↦ by
  rw [← Subtype.coe_le_coe, coe_sqrtMapI, coe_sqrtMapI]
  exact Real.sqrt_le_sqrt (Subtype.coe_le_coe.mpr h)

private lemma continuous_sqMapI : Continuous sqMapI :=
  (continuous_pow 2).comp continuous_subtype_val |>.subtype_mk _

private lemma continuous_sqrtMapI : Continuous sqrtMapI :=
  (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _

private lemma sqrtMapI_sqMapI (u : I) : sqrtMapI (sqMapI u) = u := by
  apply Subtype.ext
  rw [coe_sqrtMapI, coe_sqMapI, Real.sqrt_sq u.2.1]

private lemma sqMapI_sqrtMapI (y : I) : sqMapI (sqrtMapI y) = y := by
  apply Subtype.ext
  rw [coe_sqMapI, coe_sqrtMapI, Real.sq_sqrt y.2.1]

private lemma eVariationOn_comp_monotone_le {F : I → I} (hF : Monotone F) (g : I → ℝ) :
    eVariationOn (g ∘ F) Set.univ ≤ eVariationOn g Set.univ := by
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, -⟩⟩
  have hFu : Monotone (F ∘ u) := hF.comp hu
  have hle := eVariationOn.sum_le (f := g) (s := Set.univ) (u := F ∘ u) (n := n)
    (fun i j hij ↦ hFu hij) (fun _ ↦ Set.mem_univ _)
  exact hle

private lemma bvNorm_comp_monotone_le {F : I → I} (hF : Monotone F) {g : I → ℝ}
    (hg : BoundedVariationOn g Set.univ) :
    BoundedVariationOn (g ∘ F) Set.univ ∧ bvNorm (g ∘ F) ≤ bvNorm g := by
  have hevar : eVariationOn (g ∘ F) Set.univ ≤ eVariationOn g Set.univ :=
    eVariationOn_comp_monotone_le hF g
  have hbv : BoundedVariationOn (g ∘ F) Set.univ := ne_top_of_le_ne_top hg hevar
  refine ⟨hbv, ?_⟩
  have hvar_real : (eVariationOn (g ∘ F) Set.univ).toReal ≤ (eVariationOn g Set.univ).toReal :=
    ENNReal.toReal_mono hg hevar
  have hbdd : BddAbove (Set.range (fun y : I ↦ |g y|)) := by
    refine ⟨|g 0| + (eVariationOn g Set.univ).toReal, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hdist : |g y - g 0| ≤ (eVariationOn g Set.univ).toReal := by
      simpa only [Real.dist_eq] using hg.dist_le (Set.mem_univ y) (Set.mem_univ (0 : I))
    calc
      |g y| = |(g y - g 0) + g 0| := by ring_nf
      _ ≤ |g y - g 0| + |g 0| := abs_add_le _ _
      _ ≤ |g 0| + (eVariationOn g Set.univ).toReal := by linarith
  have hsup : ⨆ x : I, |(g ∘ F) x| ≤ ⨆ y : I, |g y| :=
    ciSup_le fun x ↦ le_ciSup hbdd (F x)
  rw [bvNorm_def, bvNorm_def]
  linarith

private lemma conjugate_system_properties {F G : I → I} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hGF : Function.LeftInverse G F) :
    let μ : Measure I := restrictIccVolume.map F
    let T : I → I := F ∘ betaMapI 2 ∘ G
    IsProbabilityMeasure μ ∧
      NullSingletonClass μ ∧
      HasBallRadiusProperty μ ∧
      MeasurePreserving T μ μ ∧
      HasL1BVCorrelationDecay μ T (fun n ↦ 2 * ((2 : ℝ)⁻¹) ^ n) := by
  let μ : Measure I := restrictIccVolume.map F
  let T : I → I := F ∘ betaMapI 2 ∘ G
  have hF_meas : Measurable F := hF_cont.measurable
  have hG_meas : Measurable G := hG_cont.measurable
  have hT_meas : Measurable T := hF_meas.comp ((measurable_betaMapI 2).comp hG_meas)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [show μ = restrictIccVolume.map F from rfl,
      Measure.map_apply hF_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hns : NullSingletonClass μ := ⟨fun y ↦ by
    rw [show μ = restrictIccVolume.map F from rfl, Measure.map_apply hF_meas
      (MeasurableSet.singleton y)]
    have hsub : F ⁻¹' {y} ⊆ {G y} := fun u hu ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hu
      rw [Set.mem_singleton_iff, ← hGF u, hu]
    exact measure_mono_null hsub (measure_singleton _)⟩
  have hball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  have hT_pres : MeasurePreserving T μ μ := by
    refine ⟨hT_meas, ?_⟩
    have hconj : T ∘ F = F ∘ betaMapI 2 := by
      ext u
      dsimp only [T, Function.comp_def]
      rw [hGF u]
    have h2 : MeasurePreserving (betaMapI 2) restrictIccVolume restrictIccVolume :=
      measurePreserving_betaMapI_restrictIccVolume (b := 2) (by decide)
    calc
      μ.map T = (restrictIccVolume.map F).map T := rfl
      _ = restrictIccVolume.map (T ∘ F) := Measure.map_map hT_meas hF_meas
      _ = restrictIccVolume.map (F ∘ betaMapI 2) := by rw [hconj]
      _ = (restrictIccVolume.map (betaMapI 2)).map F :=
          (Measure.map_map hF_meas (measurable_betaMapI 2)).symm
      _ = restrictIccVolume.map F := by rw [h2.map_eq]
  have hiter : ∀ n : ℕ, ∀ u : I, T^[n] (F u) = F ((betaMapI 2)^[n] u) := fun n ↦ by
    induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih u]
      dsimp only [T, Function.comp_def]
      rw [hGF _]
  have hdec0 := hasL1BVCorrelationDecay_restrictIccVolume_betaMapI (b := 2) (by decide)
  have hdec : HasL1BVCorrelationDecay μ T (fun n ↦ 2 * ((2 : ℝ)⁻¹) ^ n) := by
    rw [hasL1BVCorrelationDecay_iff]
    intro n f g hf hg
    have hf_int : Integrable (f ∘ F) restrictIccVolume :=
      (integrable_map_measure hf.aestronglyMeasurable hF_meas.aemeasurable).mp hf
    obtain ⟨hg_bv, hg_norm⟩ := bvNorm_comp_monotone_le hF_mono hg
    have hg_meas : Measurable g := boundedVariationOn_measurable hg
    have hf_meas : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
    have hint_lhs :
        ∫ x, f (T^[n] x) * g x ∂μ =
          ∫ u, (f ∘ F) ((betaMapI 2)^[n] u) * (g ∘ F) u ∂restrictIccVolume := by
      have hprod_meas : AEStronglyMeasurable (fun x ↦ f (T^[n] x) * g x) μ := by
        have h1 : AEStronglyMeasurable (fun x ↦ f (T^[n] x)) μ :=
          hf_meas.comp_quasiMeasurePreserving (hT_pres.iterate n).quasiMeasurePreserving
        exact h1.mul hg_meas.aestronglyMeasurable
      rw [show μ = restrictIccVolume.map F from rfl,
        integral_map hF_meas.aemeasurable hprod_meas]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [Function.comp_def]
      rw [hiter n u]
    have hint_f : ∫ x, f x ∂μ = ∫ u, (f ∘ F) u ∂restrictIccVolume :=
      integral_map hF_meas.aemeasurable hf_meas
    have hint_g : ∫ x, g x ∂μ = ∫ u, (g ∘ F) u ∂restrictIccVolume :=
      integral_map hF_meas.aemeasurable hg_meas.aestronglyMeasurable
    have hint_abs : ∫ x, |f x| ∂μ = ∫ u, |(f ∘ F) u| ∂restrictIccVolume :=
      integral_map hF_meas.aemeasurable hf_meas.norm
    have h0 := hdec0 n (f ∘ F) (g ∘ F) hf_int hg_bv
    rw [hint_lhs, hint_f, hint_g, hint_abs]
    have hpn_eq : (2 : ℝ) * (((2 : ℕ) : ℝ)⁻¹) ^ n = 2 * ((2 : ℝ)⁻¹) ^ n := by norm_num
    have hpn_nn : 0 ≤ 2 * ((2 : ℝ)⁻¹) ^ n := by positivity
    have hf_nn : 0 ≤ ∫ u, |(f ∘ F) u| ∂restrictIccVolume := integral_nonneg fun _ ↦ abs_nonneg _
    dsimp only at h0
    rw [hpn_eq] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_norm hf_nn) hpn_nn)
  exact ⟨hprob, hns, hball, hT_pres, hdec⟩

private lemma isUpperAhlforsRegular_map_sqMapI :
    IsUpperAhlforsRegular (restrictIccVolume.map sqMapI) (1 / 2) := by
  rw [isUpperAhlforsRegular_iff]
  refine ⟨by norm_num, 2 * Real.sqrt 2, by positivity, fun x _ r hr ↦ ?_⟩
  rw [Measure.map_apply continuous_sqMapI.measurable Metric.isOpen_ball.measurableSet]
  by_cases hne : (sqMapI ⁻¹' Metric.ball x r).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hsub : Subtype.val '' (sqMapI ⁻¹' Metric.ball x r) ⊆
        Set.Icc ((u₀ : ℝ) - Real.sqrt (2 * r)) ((u₀ : ℝ) + Real.sqrt (2 * r)) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_sqMapI, abs_lt]
        at hu hu₀
      have hdiff : |(u : ℝ) ^ 2 - (u₀ : ℝ) ^ 2| ≤ 2 * r := by
        rw [abs_le]
        constructor <;> linarith
      have hsq : ((u : ℝ) - u₀) ^ 2 ≤ 2 * r := by
        rcases le_total (u₀ : ℝ) u with h | h
        · have hnonneg : 0 ≤ (u : ℝ) - u₀ := sub_nonneg.mpr h
          have hsum : (u : ℝ) - u₀ ≤ (u : ℝ) + u₀ := by linarith [u₀.2.1]
          calc
            ((u : ℝ) - u₀) ^ 2 = ((u : ℝ) - u₀) * ((u : ℝ) - u₀) := sq _
            _ ≤ ((u : ℝ) - u₀) * ((u : ℝ) + u₀) := mul_le_mul_of_nonneg_left hsum hnonneg
            _ = (u : ℝ) ^ 2 - (u₀ : ℝ) ^ 2 := by ring
            _ ≤ |(u : ℝ) ^ 2 - (u₀ : ℝ) ^ 2| := le_abs_self _
            _ ≤ 2 * r := hdiff
        · have hnonneg : 0 ≤ (u₀ : ℝ) - u := sub_nonneg.mpr h
          have hsum : (u₀ : ℝ) - u ≤ (u₀ : ℝ) + u := by linarith [u.2.1]
          calc
            ((u : ℝ) - u₀) ^ 2 = ((u₀ : ℝ) - u) * ((u₀ : ℝ) - u) := by ring
            _ ≤ ((u₀ : ℝ) - u) * ((u₀ : ℝ) + u) := mul_le_mul_of_nonneg_left hsum hnonneg
            _ = (u₀ : ℝ) ^ 2 - (u : ℝ) ^ 2 := by ring
            _ = -((u : ℝ) ^ 2 - (u₀ : ℝ) ^ 2) := by ring
            _ ≤ |(u : ℝ) ^ 2 - (u₀ : ℝ) ^ 2| := neg_le_abs _
            _ ≤ 2 * r := hdiff
      have habs : |(u : ℝ) - u₀| ≤ Real.sqrt (2 * r) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
    have hmeas : MeasurableSet (sqMapI ⁻¹' Metric.ball x r) :=
      Metric.isOpen_ball.measurableSet.preimage continuous_sqMapI.measurable
    rw [restrictIccVolume_apply hmeas]
    calc
      volume (Subtype.val '' (sqMapI ⁻¹' Metric.ball x r))
          ≤ volume (Set.Icc ((u₀ : ℝ) - Real.sqrt (2 * r)) ((u₀ : ℝ) + Real.sqrt (2 * r))) :=
          measure_mono hsub
      _ = ENNReal.ofReal (((u₀ : ℝ) + Real.sqrt (2 * r)) - ((u₀ : ℝ) - Real.sqrt (2 * r))) :=
          Real.volume_Icc
      _ = ENNReal.ofReal (2 * Real.sqrt 2 * r ^ (1 / 2 : ℝ)) := by
          congr 1
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow r]
          ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]
    exact zero_le

private lemma isUpperAhlforsRegular_map_sqrtMapI :
    IsUpperAhlforsRegular (restrictIccVolume.map sqrtMapI) 1 := by
  rw [isUpperAhlforsRegular_iff]
  refine ⟨zero_lt_one, 4, by norm_num, fun x _ r hr ↦ ?_⟩
  rw [Measure.map_apply continuous_sqrtMapI.measurable Metric.isOpen_ball.measurableSet]
  have hsub : Subtype.val '' (sqrtMapI ⁻¹' Metric.ball x r) ⊆
      Set.Icc ((x : ℝ) ^ 2 - 2 * r) ((x : ℝ) ^ 2 + 2 * r) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_sqrtMapI, abs_lt]
      at hu
    have hsqrt_le : Real.sqrt (u : ℝ) ≤ 1 := Real.sqrt_le_one.mpr u.2.2
    have hsum_nn : 0 ≤ Real.sqrt (u : ℝ) + x := add_nonneg (Real.sqrt_nonneg _) x.2.1
    have hsum_le : Real.sqrt (u : ℝ) + x ≤ 2 := by linarith [x.2.2]
    have heq : (u : ℝ) - (x : ℝ) ^ 2 = (Real.sqrt (u : ℝ) - x) * (Real.sqrt (u : ℝ) + x) := by
      nth_rw 1 [← Real.sq_sqrt u.2.1]
      ring
    have habs : |(u : ℝ) - (x : ℝ) ^ 2| ≤ 2 * r := by
      rw [heq, abs_mul, abs_of_nonneg hsum_nn]
      have h1 : |Real.sqrt (u : ℝ) - x| ≤ r := abs_lt.mpr hu |>.le
      nlinarith
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  have hmeas : MeasurableSet (sqrtMapI ⁻¹' Metric.ball x r) :=
    Metric.isOpen_ball.measurableSet.preimage continuous_sqrtMapI.measurable
  rw [restrictIccVolume_apply hmeas]
  calc
    volume (Subtype.val '' (sqrtMapI ⁻¹' Metric.ball x r))
        ≤ volume (Set.Icc ((x : ℝ) ^ 2 - 2 * r) ((x : ℝ) ^ 2 + 2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal (((x : ℝ) ^ 2 + 2 * r) - ((x : ℝ) ^ 2 - 2 * r)) := Real.volume_Icc
    _ = ENNReal.ofReal (4 * r ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        congr 1
        ring

end MonotoneConjugate

/-! ### Target Radius Argument Counterexamples (`r_n(x)` vs `r_n(f(x))`) -/

section TargetRadiusMismatch

/-- Counterexample showing that the `3 * p n` event-measure error estimate fails when the ball
radius is evaluated at `x` (`twistedRecurrenceEventSource`) instead of `f(x)`: on
`(restrictIccVolume, betaMapI 2)` with `f ≡ 0` and `M n = 1 / 4`, at `n = 10` we have
`3 * p(10) < |μ(R_{10}^{source}) - M(10)|`. -/
theorem exists_abs_measureReal_twistedRecurrenceEventSource_sub_gt :
    let μ : Measure I := restrictIccVolume
    let T : I → I := betaMapI 2
    let p : ℕ → ℝ := fun n ↦ 2 * ((2 : ℝ)⁻¹) ^ n
    let M : ℕ → ℝ := fun _ ↦ 1 / 4
    let f : I → I := fun _ ↦ 0
    MeasurePreserving T μ μ ∧
      HasL1BVCorrelationDecay μ T p ∧
      HasBallRadiusProperty μ ∧
      (∀ n, M n ∈ Set.Ioo 0 1) ∧
      LipschitzWith 0 f ∧
      Monotone f ∧
      3 * p 10 < |μ.real (twistedRecurrenceEventSource T μ M f 10) - M 10| := by
  let μ : Measure I := restrictIccVolume
  let T : I → I := betaMapI 2
  let p : ℕ → ℝ := fun n ↦ 2 * ((2 : ℝ)⁻¹) ^ n
  let M : ℕ → ℝ := fun _ ↦ 1 / 4
  let f : I → I := fun _ ↦ 0
  have hT := measurePreserving_betaMapI_restrictIccVolume (b := 2) (by decide)
  have hp := hasL1BVCorrelationDecay_restrictIccVolume_betaMapI (b := 2) (by decide)
  have hball := hasBallRadiusProperty_restrictIccVolume
  have hM : ∀ n, M n ∈ Set.Ioo 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hf_lip : LipschitzWith 0 f := LipschitzWith.const' 0
  have hf_mono : Monotone f := monotone_const
  have hrad_le_quarter : ∀ x : I, targetRadius μ (1 / 4) x ≤ 1 / 4 := by
    intro x
    have hball_ge : ENNReal.ofReal (1 / 4) ≤ μ (Metric.ball x (1 / 4)) := by
      rw [show μ = restrictIccVolume from rfl,
        restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
      rcases le_or_gt (x : ℝ) (1 / 2) with hx | hx
      · have heq : ENNReal.ofReal (1 / 4) = volume (Set.Ioo (x : ℝ) (x + 1 / 4)) := by
          rw [Real.volume_Ioo]
          ring_nf
        rw [heq]
        refine measure_mono fun y hy ↦ ⟨⟨y, x.2.1.trans hy.1.le, by linarith [hy.2]⟩, ?_, rfl⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · have heq : ENNReal.ofReal (1 / 4) = volume (Set.Ioo ((x : ℝ) - 1 / 4) x) := by
          rw [Real.volume_Ioo]
          ring_nf
        rw [heq]
        refine measure_mono fun y hy ↦ ⟨⟨y, by linarith [hy.1], hy.2.le.trans x.2.2⟩, ?_, rfl⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact targetRadius_le_of_le_measure_ball hball ⟨by norm_num, by norm_num⟩ hball_ge
  have hrad_mid : ∀ x : I, (x : ℝ) ∈ Set.Icc (1 / 8) (7 / 8) →
      targetRadius μ (1 / 4) x ≤ 1 / 8 := by
    intro x hx
    have hball_ge : ENNReal.ofReal (1 / 4) ≤ μ (Metric.ball x (1 / 8)) := by
      rw [show μ = restrictIccVolume from rfl,
        restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
      have heq : ENNReal.ofReal (1 / 4) = volume (Set.Ioo ((x : ℝ) - 1 / 8) (x + 1 / 8)) := by
        rw [Real.volume_Ioo]
        ring_nf
      rw [heq]
      refine measure_mono fun y hy ↦ ⟨⟨y, by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩,
        ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact targetRadius_le_of_le_measure_ball hball ⟨by norm_num, by norm_num⟩ hball_ge
  let B₁ : Set I := Metric.ball (0 : I) (1 / 8)
  let B₂ : Set I := Metric.ball (0 : I) (1 / 4)
  let E₁ : Set I := Metric.ball (0 : I) (1 / 8)
  let E₂ : Set I := Metric.ball (1 : I) (1 / 8)
  have hsub : twistedRecurrenceEventSource T μ M f 10 ⊆
      (T^[10] ⁻¹' B₁) ∪ ((T^[10] ⁻¹' B₂ ∩ E₁) ∪ (T^[10] ⁻¹' B₂ ∩ E₂)) := by
    intro x hx
    rw [mem_twistedRecurrenceEventSource_iff, Metric.mem_ball] at hx
    rcases lt_or_ge (x : ℝ) (1 / 8) with hx0 | hx0
    · right
      left
      refine ⟨?_, ?_⟩
      · rw [Set.mem_preimage, Metric.mem_ball]
        exact hx.trans_le (hrad_le_quarter x)
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
          abs_of_nonneg x.2.1]
        exact hx0
    · rcases le_or_gt (x : ℝ) (7 / 8) with hx1 | hx1
      · left
        rw [Set.mem_preimage, Metric.mem_ball]
        exact hx.trans_le (hrad_mid x ⟨hx0, hx1⟩)
      · right
        right
        refine ⟨?_, ?_⟩
        · rw [Set.mem_preimage, Metric.mem_ball]
          exact hx.trans_le (hrad_le_quarter x)
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
            abs_of_nonneg (by linarith [x.2.2])]
          linarith
  have hB₁_real : μ.real (T^[10] ⁻¹' B₁) = 1 / 8 := by
    rw [measureReal_def,
      (hT.iterate 10).measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
    have himg : Subtype.val '' B₁ = Set.Ico 0 (1 / 8) := by
      ext y
      simp only [Set.mem_image, B₁, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        Set.Icc.coe_zero, sub_zero, Set.mem_Ico]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [abs_of_nonneg z.2.1] at hz
        exact ⟨z.2.1, hz⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨⟨y, hy0, by linarith⟩, ?_, rfl⟩
        rwa [abs_of_nonneg hy0]
    rw [himg, Real.volume_Ico]
    norm_num
  have hB₂_real : μ.real B₂ = 1 / 4 := by
    rw [measureReal_def, show μ = restrictIccVolume from rfl,
      restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
    have himg : Subtype.val '' B₂ = Set.Ico 0 (1 / 4) := by
      ext y
      simp only [Set.mem_image, B₂, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        Set.Icc.coe_zero, sub_zero, Set.mem_Ico]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [abs_of_nonneg z.2.1] at hz
        exact ⟨z.2.1, hz⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨⟨y, hy0, by linarith⟩, ?_, rfl⟩
        rwa [abs_of_nonneg hy0]
    rw [himg, Real.volume_Ico]
    norm_num
  have hE₁_real : μ.real E₁ = 1 / 8 := by
    rw [measureReal_def, show μ = restrictIccVolume from rfl,
      restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
    have himg : Subtype.val '' E₁ = Set.Ico 0 (1 / 8) := by
      ext y
      simp only [Set.mem_image, E₁, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        Set.Icc.coe_zero, sub_zero, Set.mem_Ico]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [abs_of_nonneg z.2.1] at hz
        exact ⟨z.2.1, hz⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨⟨y, hy0, by linarith⟩, ?_, rfl⟩
        rwa [abs_of_nonneg hy0]
    rw [himg, Real.volume_Ico]
    norm_num
  have hE₂_real : μ.real E₂ = 1 / 8 := by
    rw [measureReal_def, show μ = restrictIccVolume from rfl,
      restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
    have himg : Subtype.val '' E₂ = Set.Ioc (7 / 8) 1 := by
      ext y
      simp only [Set.mem_image, E₂, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        Set.Icc.coe_one, Set.mem_Ioc]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [abs_sub_comm, abs_of_nonneg (by linarith [z.2.2])] at hz
        exact ⟨by linarith, z.2.2⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨⟨y, by linarith, hy1⟩, ?_, rfl⟩
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    rw [himg, Real.volume_Ioc]
    norm_num
  have hp' : HasL1BVCorrelationDecay μ T p := by
    simpa only [Nat.cast_ofNat] using hp
  have hmix1 := measureReal_preimage_iterate_inter_le_of_hasL1BVCorrelationDecay hT hp'
    (E := B₂) Metric.isOpen_ball.measurableSet (0 : I) (1 / 8) 10
  have hmix2 := measureReal_preimage_iterate_inter_le_of_hasL1BVCorrelationDecay hT hp'
    (E := B₂) Metric.isOpen_ball.measurableSet (1 : I) (1 / 8) 10
  have hm1_le : μ.real (T^[10] ⁻¹' B₂ ∩ E₁) ≤ 1 / 32 + (3 / 4) * p 10 := by
    have h1 := (abs_le.mp hmix1).2
    change μ.real (T^[10] ⁻¹' B₂ ∩ E₁) - μ.real B₂ * μ.real E₁ ≤ 3 * μ.real B₂ * p 10 at h1
    rw [hB₂_real, hE₁_real] at h1
    linarith
  have hm2_le : μ.real (T^[10] ⁻¹' B₂ ∩ E₂) ≤ 1 / 32 + (3 / 4) * p 10 := by
    have h1 := (abs_le.mp hmix2).2
    change μ.real (T^[10] ⁻¹' B₂ ∩ E₂) - μ.real B₂ * μ.real E₂ ≤ 3 * μ.real B₂ * p 10 at h1
    rw [hB₂_real, hE₂_real] at h1
    linarith
  have hμ_ev_le : μ.real (twistedRecurrenceEventSource T μ M f 10) ≤
      μ.real (T^[10] ⁻¹' B₁) + μ.real (T^[10] ⁻¹' B₂ ∩ E₁) + μ.real (T^[10] ⁻¹' B₂ ∩ E₂) := by
    calc
      μ.real (twistedRecurrenceEventSource T μ M f 10)
          ≤ μ.real ((T^[10] ⁻¹' B₁) ∪ ((T^[10] ⁻¹' B₂ ∩ E₁) ∪ (T^[10] ⁻¹' B₂ ∩ E₂))) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ μ.real (T^[10] ⁻¹' B₁) +
            μ.real ((T^[10] ⁻¹' B₂ ∩ E₁) ∪ (T^[10] ⁻¹' B₂ ∩ E₂)) :=
          measureReal_union_le _ _
      _ ≤ μ.real (T^[10] ⁻¹' B₁) + (μ.real (T^[10] ⁻¹' B₂ ∩ E₁) + μ.real (T^[10] ⁻¹' B₂ ∩ E₂)) :=
          add_le_add le_rfl (measureReal_union_le _ _)
      _ = _ := by ring
  have hμ_ub : μ.real (twistedRecurrenceEventSource T μ M f 10) ≤ 3 / 16 + (3 / 2) * p 10 := by
    linarith [hB₁_real, hm1_le, hm2_le]
  refine ⟨hT, hp', hball, hM, hf_lip, hf_mono, ?_⟩
  have hp10 : p 10 = 1 / 512 := by
    dsimp [p]
    norm_num
  have hdiff : M 10 - μ.real (twistedRecurrenceEventSource T μ M f 10) ≤
      |μ.real (twistedRecurrenceEventSource T μ M f 10) - M 10| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hval : 3 * p 10 < M 10 - (3 / 16 + (3 / 2) * p 10) := by
    change 3 * p 10 < (1 / 4 : ℝ) - (3 / 16 + (3 / 2) * p 10)
    rw [hp10]
    norm_num
  exact lt_of_lt_of_le (by linarith only [hval, hμ_ub]) hdiff

private lemma piecewiseConst_props (c : I) :
    let f : I → I := fun _ ↦ c
    IsPiecewiseLipschitz f ∧ IsPiecewiseMonotone f := by
  refine ⟨?_, ?_⟩
  · rw [isPiecewiseLipschitz_iff]
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
      Set.sUnion_singleton _, fun s hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨Set.ordConnected_univ, 0, lipschitzOnWith_univ.mpr (LipschitzWith.const' c)⟩
  · rw [isPiecewiseMonotone_iff]
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
      Set.sUnion_singleton _, fun s hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨Set.ordConnected_univ, Or.inl fun _ _ _ _ _ ↦ le_rfl⟩

/-- Counterexample showing that the convergence zero-measure law fails when `R({M_n}_n, f)` uses
the starting-point radius `r_n(x)` (`twistedRecurrenceSetSource`) instead of `r_n(f(x))`: with
`μ = (u ↦ u ^ 2)_* λ`, `T = sqMapI ∘ betaMapI 2 ∘ sqrtMapI`, `f ≡ 0`, and
`M n = 1 / (4 * (n + 2) ^ 2)` (summable), all hypotheses hold yet `μ (R^{source}) ≠ 0`. -/
theorem exists_twistedRecurrenceSetSource_measure_ne_zero :
    ∃ (μ : Measure I) (_ : IsProbabilityMeasure μ) (T : I → I) (p M : ℕ → ℝ) (f : I → I),
      MeasurePreserving T μ μ ∧
      HasL1BVCorrelationDecay μ T p ∧
      Summable p ∧
      HasBallRadiusProperty μ ∧
      (∀ n, M n ∈ Set.Ioo 0 1) ∧
      Summable M ∧
      IsPiecewiseLipschitz f ∧
      IsPiecewiseMonotone f ∧
      μ (twistedRecurrenceSetSource T μ M f) ≠ 0 := by
  let μ : Measure I := restrictIccVolume.map sqMapI
  let T : I → I := sqMapI ∘ betaMapI 2 ∘ sqrtMapI
  let p : ℕ → ℝ := fun n ↦ 2 * ((2 : ℝ)⁻¹) ^ n
  let M : ℕ → ℝ := fun n ↦ 1 / (4 * ((n : ℝ) + 2) ^ 2)
  let f : I → I := fun _ ↦ 0
  obtain ⟨hprob, -, hball, hT, hdec⟩ :=
    conjugate_system_properties monotone_sqMapI continuous_sqMapI continuous_sqrtMapI
      sqrtMapI_sqMapI
  have hμ_reg : IsUpperAhlforsRegular μ (1 / 2) := isUpperAhlforsRegular_map_sqMapI
  have hp_sum : Summable p :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hM : ∀ n, M n ∈ Set.Ioo 0 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hM_sum : Summable M := by
    have h2 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
      simp [one_div]
    have hshift : Summable (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) ^ 2)) :=
      h2.comp_injective (add_left_injective 2)
    have heq : M = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2)) := by
      ext n
      dsimp [M]
      push_cast
      field_simp
    rw [heq]
    exact hshift.mul_left _
  obtain ⟨hf_lip, hf_mono⟩ := piecewiseConst_props 0
  let M' : ℕ → ℝ := fun n ↦ 1 / (4 * ((n : ℝ) + 2))
  have hM' : ∀ n, M' n ∈ Set.Ioo 0 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hM'_div : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M' n : ℝ) : EReal)) Filter.atTop = ⊤ := by
    have heq : M' = fun n : ℕ ↦ (1 / 4 : ℝ) / ((n : ℝ) + 2) := by
      ext n
      dsimp [M']
      exact (div_div 1 4 ((n : ℝ) + 2)).symm
    rw [heq]
    exact limsup_const_div_add_two_eq_top (by norm_num)
  have htw_one : μ (twistedRecurrenceSet T μ M' f) = 1 :=
    measure_twistedRecurrenceSet_eq_one hT (by norm_num) ⟨by norm_num, by norm_num⟩ hdec hμ_reg
      hM' hf_lip hf_mono hM'_div
  have hrad_ge : ∀ x : I, (1 / 2 : ℝ) ≤ x → ∀ n : ℕ, M n / 3 ≤ targetRadius μ (M n) x := by
    intro x hx n
    have hMn_le : M n ≤ 1 / 16 := by
      dsimp [M]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_pos : 0 < M n / 3 := by positivity [(hM n).1]
    have hball_lt : μ (Metric.ball x (M n / 3)) < ENNReal.ofReal (M n) := by
      rw [show μ = restrictIccVolume.map sqMapI from rfl,
        Measure.map_apply continuous_sqMapI.measurable Metric.isOpen_ball.measurableSet]
      have hsub : Subtype.val '' (sqMapI ⁻¹' Metric.ball x (M n / 3)) ⊆
          Set.Ioo (Real.sqrt (x : ℝ) - M n / 3) (Real.sqrt (x : ℝ) + M n / 3) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_sqMapI, abs_lt]
          at hu
        have hu_sq_gt : 1 / 4 < (u : ℝ) ^ 2 := by linarith [hu.1, hMn_le]
        have hu_gt : 1 / 2 < (u : ℝ) := by
          by_contra! hle
          have h1 : (u : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ u.2.1 hle 2
          linarith
        have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (x : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
        have hsum_gt : (1 : ℝ) < (u : ℝ) + Real.sqrt (x : ℝ) := by linarith
        have hdiff_sq :
            ((u : ℝ) - Real.sqrt (x : ℝ)) * ((u : ℝ) + Real.sqrt (x : ℝ)) = (u : ℝ) ^ 2 - x := by
          calc
            ((u : ℝ) - Real.sqrt (x : ℝ)) * ((u : ℝ) + Real.sqrt (x : ℝ))
                = (u : ℝ) ^ 2 - (Real.sqrt (x : ℝ)) ^ 2 := by ring
            _ = (u : ℝ) ^ 2 - x := by rw [Real.sq_sqrt x.2.1]
        have habs_mul :
            |(u : ℝ) - Real.sqrt (x : ℝ)| * |(u : ℝ) + Real.sqrt (x : ℝ)| = |(u : ℝ) ^ 2 - x| := by
          rw [← abs_mul, hdiff_sq]
        have habs_lt : |(u : ℝ) - Real.sqrt (x : ℝ)| < M n / 3 := by
          have h1 : |(u : ℝ) - Real.sqrt (x : ℝ)| ≤
              |(u : ℝ) - Real.sqrt (x : ℝ)| * ((u : ℝ) + Real.sqrt (x : ℝ)) :=
            le_mul_of_one_le_right (abs_nonneg _) hsum_gt.le
          have h2 : |(u : ℝ) + Real.sqrt (x : ℝ)| = (u : ℝ) + Real.sqrt (x : ℝ) :=
            abs_of_pos (by linarith)
          rw [h2] at habs_mul
          have h3 : |(u : ℝ) ^ 2 - x| < M n / 3 := abs_lt.mpr hu
          linarith
        rw [abs_lt] at habs_lt
        exact ⟨by linarith, by linarith⟩
      have hmeas : MeasurableSet (sqMapI ⁻¹' Metric.ball x (M n / 3)) :=
        Metric.isOpen_ball.measurableSet.preimage continuous_sqMapI.measurable
      rw [restrictIccVolume_apply hmeas]
      calc
        volume (Subtype.val '' (sqMapI ⁻¹' Metric.ball x (M n / 3)))
            ≤ volume (Set.Ioo (Real.sqrt (x : ℝ) - M n / 3) (Real.sqrt (x : ℝ) + M n / 3)) :=
              measure_mono hsub
        _ = ENNReal.ofReal (2 * M n / 3) := by
            rw [Real.volume_Ioo]
            congr 1
            ring
        _ < ENNReal.ofReal (M n) := by
            refine (ENNReal.ofReal_lt_ofReal_iff (hM n).1).mpr ?_
            linarith [(hM n).1]
    by_contra! hlt
    have hcontr : ENNReal.ofReal (M n) ≤ μ (Metric.ball x (M n / 3)) := by
      calc
        ENNReal.ofReal (M n) = μ (Metric.ball x (targetRadius μ (M n) x)) :=
          (measure_ball_targetRadius hball (hM n) x).symm
        _ ≤ μ (Metric.ball x (M n / 3)) := measure_mono (Metric.ball_subset_ball hlt.le)
    exact hball_lt.not_ge hcontr
  have hrad_zero : ∀ n : ℕ, targetRadius μ (M' n) 0 < M n / 3 := by
    intro n
    have hball_ge : ENNReal.ofReal (M' n) ≤ μ (Metric.ball (0 : I) (M n / 4)) := by
      rw [show μ = restrictIccVolume.map sqMapI from rfl,
        Measure.map_apply continuous_sqMapI.measurable Metric.isOpen_ball.measurableSet]
      have hmeas : MeasurableSet (sqMapI ⁻¹' Metric.ball (0 : I) (M n / 4)) :=
        Metric.isOpen_ball.measurableSet.preimage continuous_sqMapI.measurable
      rw [restrictIccVolume_apply hmeas]
      have heq_vol : ENNReal.ofReal (M' n) = volume (Set.Ico (0 : ℝ) (M' n)) := by
        rw [Real.volume_Ico, sub_zero]
      rw [heq_vol]
      refine measure_mono fun y hy ↦ ?_
      have hy_lt1 : y ≤ 1 := hy.2.le.trans (hM' n).2.le
      refine ⟨⟨y, hy.1, hy_lt1⟩, ?_, rfl⟩
      rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_sqMapI,
        Set.Icc.coe_zero, sub_zero, abs_of_nonneg (sq_nonneg y)]
      have hsq : y ^ 2 < (M' n) ^ 2 := by nlinarith [hy.1, hy.2]
      have hM'_sq : (M' n) ^ 2 = M n / 4 := by
        dsimp [M', M]
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      linarith
    have hle := targetRadius_le_of_le_measure_ball hball (hM' n) hball_ge
    linarith [(hM n).1]
  let A : Set I := {x : I | (1 / 2 : ℝ) ≤ x}
  have hsub : twistedRecurrenceSet T μ M' f ∩ A ⊆ twistedRecurrenceSetSource T μ M f := by
    intro x ⟨hx_rec, hxA⟩
    rw [mem_twistedRecurrenceSet_iff] at hx_rec
    rw [mem_twistedRecurrenceSetSource_iff]
    refine hx_rec.mono fun n hn ↦ ?_
    rw [Metric.mem_ball] at hn ⊢
    change dist (T^[n] x) (0 : I) < targetRadius μ (M' n) 0 at hn
    exact hn.trans ((hrad_zero n).trans_le (hrad_ge x hxA n))
  have hμ_A : (1 / 4 : ℝ≥0∞) ≤ μ A := by
    have hA_meas : MeasurableSet A := measurableSet_Ici.preimage measurable_subtype_coe
    rw [show μ = restrictIccVolume.map sqMapI from rfl,
      Measure.map_apply continuous_sqMapI.measurable hA_meas,
      restrictIccVolume_apply (hA_meas.preimage continuous_sqMapI.measurable)]
    have heq : (1 / 4 : ℝ≥0∞) = volume (Set.Icc (3 / 4 : ℝ) 1) := by
      rw [Real.volume_Icc]
      norm_num
      simp
    rw [heq]
    refine measure_mono fun y hy ↦ ⟨⟨y, by linarith [hy.1], hy.2⟩, ?_, rfl⟩
    change (1 / 2 : ℝ) ≤ y ^ 2
    nlinarith [hy.1]
  have hμ_inter : μ A ≤ μ (twistedRecurrenceSet T μ M' f ∩ A) := by
    have hsubA :
        A ⊆ (twistedRecurrenceSet T μ M' f ∩ A) ∪ (twistedRecurrenceSet T μ M' f)ᶜ := by
      intro x hxA
      by_cases hx : x ∈ twistedRecurrenceSet T μ M' f
      · exact Or.inl ⟨hx, hxA⟩
      · exact Or.inr hx
    have hcompl : μ (twistedRecurrenceSet T μ M' f)ᶜ = 0 := by
      have htw_meas : MeasurableSet (twistedRecurrenceSet T μ M' f) :=
        measurableSet_twistedRecurrenceSet hT.measurable hf_lip hball hM'
      exact (prob_compl_eq_zero_iff (μ := μ) htw_meas).mpr htw_one
    calc
      μ A ≤ μ ((twistedRecurrenceSet T μ M' f ∩ A) ∪ (twistedRecurrenceSet T μ M' f)ᶜ) :=
        measure_mono hsubA
      _ ≤ μ (twistedRecurrenceSet T μ M' f ∩ A) + μ (twistedRecurrenceSet T μ M' f)ᶜ :=
        measure_union_le _ _
      _ = μ (twistedRecurrenceSet T μ M' f ∩ A) := by rw [hcompl, add_zero]
  have hμ_pos : 0 < μ (twistedRecurrenceSetSource T μ M f) :=
    (by norm_num : (0 : ℝ≥0∞) < 1 / 4).trans_le
      (hμ_A.trans (hμ_inter.trans (measure_mono hsub)))
  exact ⟨μ, hprob, T, p, M, f, hT, hdec, hp_sum, hball, hM, hM_sum, hf_lip, hf_mono,
    hμ_pos.ne'⟩

private lemma limsup_sum_eq_top_of_le {A B : ℕ → ℝ} (hle : ∀ n, A n ≤ B n)
    (hA : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, A n : ℝ) : EReal)) Filter.atTop = ⊤) :
    ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, B n : ℝ) : EReal)) Filter.atTop = ⊤ := by
  intro q hq
  have hsum_le : ∀ N : ℕ,
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, A n : ℝ) : EReal) ≤
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, B n : ℝ) : EReal) := fun N ↦
    EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun n _ ↦ hle n)
  have hbd1 : IsBoundedUnder (· ≥ ·) Filter.atTop (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, A n : ℝ) : EReal)) :=
    isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩
  have hbd2 : IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, B n : ℝ) : EReal)) :=
    isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩
  have hmono := Filter.limsup_le_limsup (Eventually.of_forall hsum_le) hbd1.isCobounded_le hbd2
  rw [hA q hq] at hmono
  exact top_le_iff.mp hmono

/-- Counterexample showing that the divergence full-measure law fails when `R({M_n}_n, f)` uses
the starting-point radius `r_n(x)` (`twistedRecurrenceSetSource`) instead of `r_n(f(x))`: with
`μ = (u ↦ √u)_* λ`, `T = sqrtMapI ∘ betaMapI 2 ∘ sqMapI`, `f ≡ 0`, and
`M n = 1 / (10 * (n + 2) ^ (2 / 3))`, all hypotheses hold yet `μ (R^{source}) ≤ 1 / 16 < 1`. -/
theorem exists_twistedRecurrenceSetSource_measure_ne_one :
    ∃ (μ : Measure I) (_ : IsProbabilityMeasure μ) (T : I → I) (C γ s : ℝ) (M : ℕ → ℝ)
      (f : I → I),
      0 < C ∧ γ ∈ Set.Ioo 0 1 ∧
      MeasurePreserving T μ μ ∧
      HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n) ∧
      IsUpperAhlforsRegular μ s ∧
      (∀ n, M n ∈ Set.Ioo 0 1) ∧
      IsPiecewiseLipschitz f ∧
      IsPiecewiseMonotone f ∧
      (∀ q > 0, Filter.limsup (fun N : ℕ ↦
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal)) Filter.atTop = ⊤) ∧
      μ (twistedRecurrenceSetSource T μ M f) ≠ 1 := by
  let μ : Measure I := restrictIccVolume.map sqrtMapI
  let T : I → I := sqrtMapI ∘ betaMapI 2 ∘ sqMapI
  let M : ℕ → ℝ := fun n ↦ 1 / (10 * ((n : ℝ) + 2) ^ (2 / 3 : ℝ))
  let f : I → I := fun _ ↦ 0
  obtain ⟨hprob, -, hball, hT, hdec⟩ :=
    conjugate_system_properties monotone_sqrtMapI continuous_sqrtMapI continuous_sqMapI
      sqMapI_sqrtMapI
  have hμ_reg : IsUpperAhlforsRegular μ 1 := isUpperAhlforsRegular_map_sqrtMapI
  have hM_le_tenth : ∀ n : ℕ, M n ≤ 1 / 10 := fun n ↦ by
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num)
    dsimp [M]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hM : ∀ n : ℕ, M n ∈ Set.Ioo 0 1 := fun n ↦
    ⟨by dsimp [M]; positivity, (hM_le_tenth n).trans_lt (by norm_num)⟩
  obtain ⟨hf_lip, hf_mono⟩ := piecewiseConst_props 0
  have hdiv : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal)) Filter.atTop = ⊤ := by
    have hle : ∀ n : ℕ, (1 / 10 : ℝ) / ((n : ℝ) + 2) ≤ M n := fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hrpow_le : ((n : ℝ) + 2) ^ (2 / 3 : ℝ) ≤ (n : ℝ) + 2 := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      dsimp [M]
      rw [div_div]
      gcongr
    exact limsup_sum_eq_top_of_le hle (limsup_const_div_add_two_eq_top (by norm_num))
  have hrad_le : ∀ x : I, (1 / 4 : ℝ) ≤ x → ∀ n : ℕ, targetRadius μ (M n) x ≤ 2 * M n := by
    intro x hx n
    have hMn_pos : 0 < M n := (hM n).1
    have hMn_tenth : M n ≤ 1 / 10 := hM_le_tenth n
    have hball_ge : ENNReal.ofReal (M n) ≤ μ (Metric.ball x (2 * M n)) := by
      rw [show μ = restrictIccVolume.map sqrtMapI from rfl,
        Measure.map_apply continuous_sqrtMapI.measurable Metric.isOpen_ball.measurableSet,
        restrictIccVolume_apply (Metric.isOpen_ball.measurableSet.preimage
          continuous_sqrtMapI.measurable)]
      rcases le_or_gt (x : ℝ) (3 / 4) with hx_le | hx_gt
      · have hhi : (x : ℝ) + 2 * M n ≤ 1 := by linarith
        have hlen : M n ≤ ((x : ℝ) + 2 * M n) ^ 2 - (x : ℝ) ^ 2 := by
          have heq : ((x : ℝ) + 2 * M n) ^ 2 - (x : ℝ) ^ 2 =
              4 * (x : ℝ) * M n + 4 * M n ^ 2 := by ring
          rw [heq]
          nlinarith [sq_nonneg (M n)]
        have hvol_le : ENNReal.ofReal (M n) ≤
            volume (Set.Ioo ((x : ℝ) ^ 2) (((x : ℝ) + 2 * M n) ^ 2)) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_le_ofReal hlen
        refine hvol_le.trans (measure_mono fun u hu ↦ ?_)
        have hu0 : 0 ≤ u := (sq_nonneg (x : ℝ)).trans hu.1.le
        have hu1 : u ≤ 1 := hu.2.le.trans (by nlinarith [hhi, x.2.1])
        refine ⟨⟨u, hu0, hu1⟩, ?_, rfl⟩
        rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_sqrtMapI, abs_lt]
        have hx_lt : (x : ℝ) < Real.sqrt u := by
          rw [← Real.sqrt_sq x.2.1]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hu.1
        have hlt_hi : Real.sqrt u < (x : ℝ) + 2 * M n := by
          rw [← Real.sqrt_sq (by linarith [x.2.1] : 0 ≤ (x : ℝ) + 2 * M n)]
          exact Real.sqrt_lt_sqrt hu0 hu.2
        exact ⟨by linarith, by linarith⟩
      · have hlo : 1 / 2 < (x : ℝ) - 2 * M n := by linarith
        have hlen : M n ≤ (x : ℝ) ^ 2 - ((x : ℝ) - 2 * M n) ^ 2 := by
          have heq : (x : ℝ) ^ 2 - ((x : ℝ) - 2 * M n) ^ 2 =
              4 * ((x : ℝ) - M n) * M n := by ring
          rw [heq]
          nlinarith
        have hvol_le : ENNReal.ofReal (M n) ≤
            volume (Set.Ioo (((x : ℝ) - 2 * M n) ^ 2) ((x : ℝ) ^ 2)) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_le_ofReal hlen
        refine hvol_le.trans (measure_mono fun u hu ↦ ?_)
        have hu0 : 0 ≤ u := (sq_nonneg ((x : ℝ) - 2 * M n)).trans hu.1.le
        have hu1 : u ≤ 1 := hu.2.le.trans (by nlinarith [x.2.1, x.2.2])
        refine ⟨⟨u, hu0, hu1⟩, ?_, rfl⟩
        rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_sqrtMapI, abs_lt]
        have hlo_lt : (x : ℝ) - 2 * M n < Real.sqrt u := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ (x : ℝ) - 2 * M n)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hu.1
        have hlt_x : Real.sqrt u < (x : ℝ) := by
          rw [← Real.sqrt_sq x.2.1]
          exact Real.sqrt_lt_sqrt hu0 hu.2
        exact ⟨by linarith, by linarith⟩
    exact targetRadius_le_of_le_measure_ball hball (hM n) hball_ge
  let E : ℕ → Set I := fun n ↦ T^[n] ⁻¹' Metric.ball (0 : I) (2 * M n)
  let A : Set I := {x : I | (x : ℝ) < 1 / 4}
  have hsub : twistedRecurrenceSetSource T μ M f ⊆ A ∪ Filter.limsup E Filter.atTop := by
    intro x hx
    rcases lt_or_ge (x : ℝ) (1 / 4) with hxA | hx_ge
    · exact Or.inl hxA
    · right
      rw [mem_twistedRecurrenceSetSource_iff] at hx
      rw [Filter.mem_limsup_iff_frequently_mem]
      refine hx.mono fun n hn ↦ ?_
      change T^[n] x ∈ Metric.ball (0 : I) (targetRadius μ (M n) x) at hn
      exact Metric.ball_subset_ball (hrad_le x hx_ge n) hn
  have hE_sum : Summable (fun n : ℕ ↦ μ.real (E n)) := by
    have hE_le : ∀ n : ℕ, μ.real (E n) ≤ (1 / 25 : ℝ) / ((n : ℝ) + 2) ^ (4 / 3 : ℝ) := by
      intro n
      have hpres := (hT.iterate n).measure_preimage
        (Metric.isOpen_ball (x := (0 : I)) (ε := 2 * M n)).measurableSet.nullMeasurableSet
      have hmeas_pre : MeasurableSet (sqrtMapI ⁻¹' Metric.ball (0 : I) (2 * M n)) :=
        Metric.isOpen_ball.measurableSet.preimage continuous_sqrtMapI.measurable
      have himg : Subtype.val '' (sqrtMapI ⁻¹' Metric.ball (0 : I) (2 * M n)) ⊆
          Set.Ico (0 : ℝ) ((2 * M n) ^ 2) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_sqrtMapI,
          Set.Icc.coe_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hu
        have hlt : (u : ℝ) < (2 * M n) ^ 2 := by
          rw [← Real.sq_sqrt u.2.1]
          exact pow_lt_pow_left₀ hu (Real.sqrt_nonneg _) (by decide)
        exact ⟨u.2.1, hlt⟩
      have hμE : μ (E n) ≤ ENNReal.ofReal ((2 * M n) ^ 2) := by
        calc
          μ (E n) = μ (Metric.ball (0 : I) (2 * M n)) := hpres
          _ = volume (Subtype.val '' (sqrtMapI ⁻¹' Metric.ball (0 : I) (2 * M n))) := by
              rw [show μ = restrictIccVolume.map sqrtMapI from rfl,
                Measure.map_apply continuous_sqrtMapI.measurable Metric.isOpen_ball.measurableSet,
                restrictIccVolume_apply hmeas_pre]
          _ ≤ volume (Set.Ico (0 : ℝ) ((2 * M n) ^ 2)) := measure_mono himg
          _ = ENNReal.ofReal ((2 * M n) ^ 2) := by rw [Real.volume_Ico, sub_zero]
      have hreal : μ.real (E n) ≤ (2 * M n) ^ 2 := by
        rw [measureReal_def]
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμE
        rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at h
      have heq : (2 * M n) ^ 2 = (1 / 25 : ℝ) / ((n : ℝ) + 2) ^ (4 / 3 : ℝ) := by
        have hrpow2 : (((n : ℝ) + 2) ^ (2 / 3 : ℝ)) ^ 2 = ((n : ℝ) + 2) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
          congr 1
          norm_num
        dsimp [M]
        rw [mul_div_assoc', div_pow, mul_pow, mul_pow, hrpow2]
        field_simp
        norm_num
      linarith
    have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ (4 / 3 : ℝ)) := by
      have h1 := hbase.comp_injective (add_left_injective 2)
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      push_cast
      rfl
    have hdom : Summable (fun n : ℕ ↦ (1 / 25 : ℝ) / ((n : ℝ) + 2) ^ (4 / 3 : ℝ)) := by
      have heq : (fun n : ℕ ↦ (1 / 25 : ℝ) / ((n : ℝ) + 2) ^ (4 / 3 : ℝ)) =
          fun n : ℕ ↦ (1 / 25 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 2) ^ (4 / 3 : ℝ)) := by
        ext n
        ring
      rw [heq]
      exact hshift.mul_left _
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_le hdom
  have hlim_zero : μ (Filter.limsup E Filter.atTop) = 0 :=
    ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hE_sum
  have hμA_le : μ A ≤ ENNReal.ofReal (1 / 16) := by
    have hA_meas : MeasurableSet A := measurableSet_Iio.preimage measurable_subtype_coe
    rw [show μ = restrictIccVolume.map sqrtMapI from rfl,
      Measure.map_apply continuous_sqrtMapI.measurable hA_meas,
      restrictIccVolume_apply (hA_meas.preimage continuous_sqrtMapI.measurable)]
    have hsubA : Subtype.val '' (sqrtMapI ⁻¹' A) ⊆ Set.Ico (0 : ℝ) (1 / 16) := by
      rintro _ ⟨u, hu, rfl⟩
      change Real.sqrt (u : ℝ) < 1 / 4 at hu
      have hlt : (u : ℝ) < 1 / 16 := by
        rw [← Real.sq_sqrt u.2.1]
        have : (Real.sqrt (u : ℝ)) ^ 2 < (1 / 4 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hu (Real.sqrt_nonneg _) (by decide)
        linarith
      exact ⟨u.2.1, hlt⟩
    calc
      volume (Subtype.val '' (sqrtMapI ⁻¹' A)) ≤ volume (Set.Ico (0 : ℝ) (1 / 16)) :=
        measure_mono hsubA
      _ = ENNReal.ofReal (1 / 16) := by rw [Real.volume_Ico, sub_zero]
  have hμ_lt1 : μ (twistedRecurrenceSetSource T μ M f) < 1 := by
    calc
      μ (twistedRecurrenceSetSource T μ M f)
          ≤ μ (A ∪ Filter.limsup E Filter.atTop) := measure_mono hsub
      _ ≤ μ A + μ (Filter.limsup E Filter.atTop) := measure_union_le _ _
      _ = μ A := by rw [hlim_zero, add_zero]
      _ ≤ ENNReal.ofReal (1 / 16) := hμA_le
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  have hdec' : HasL1BVCorrelationDecay μ T (fun n ↦ 2 * (1 / 2 : ℝ) ^ n) := by
    simpa only [one_div] using hdec
  exact ⟨μ, hprob, T, 2, 1 / 2, 1, M, f, by norm_num, ⟨by norm_num, by norm_num⟩, hT, hdec',
    hμ_reg, hM, hf_lip, hf_mono, hdiv, hμ_lt1.ne⟩

end TargetRadiusMismatch

/-! ### Ahlfors Regular Divergence Corollary Counterexamples -/

section AhlforsDivergenceErrata

/-- Counterexample showing that a divergent sequence `M : ℕ → (0, 1)` satisfying the
logarithmic-tail divergence condition cannot replace `ψ(n)^δ` in the Ahlfors-regular divergence
theorem: on `(restrictIccVolume, betaMapI 2)` with `f = id`, `ψ n = (1 / 4) ^ (n + 1)`, and
`M n = 1 / (3 * (n + 2))`, every hypothesis holds yet
`restrictIccVolume (metricRecurrenceSet (betaMapI 2) ψ id) = 0 ≠ 1`. -/
theorem exists_ahlfors_metricRecurrenceSet_eq_zero_of_divergent_M :
    ∃ (μ : Measure I) (_ : IsProbabilityMeasure μ) (T : I → I) (C γ δ : ℝ) (ψ M : ℕ → ℝ)
      (f : I → I),
      0 < C ∧ γ ∈ Set.Ioo 0 1 ∧
      MeasurePreserving T μ μ ∧
      HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n) ∧
      IsAhlforsRegular μ δ ∧
      IsPiecewiseLipschitz f ∧
      IsPiecewiseMonotone f ∧
      (∀ᵐ x ∂μ, f x ∈ μ.support) ∧
      (∀ n, 0 < ψ n) ∧
      (∀ n, M n ∈ Set.Ioo 0 1) ∧
      (∀ q > 0, Filter.limsup (fun N : ℕ ↦
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal)) Filter.atTop = ⊤) ∧
      μ (metricRecurrenceSet T ψ f) ≠ 1 := by
  let ψ : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ (n + 1)
  let M : ℕ → ℝ := fun n ↦ 1 / (3 * ((n : ℝ) + 2))
  have hT := measurePreserving_betaMapI_restrictIccVolume (b := 2) (by decide)
  have hp := hasL1BVCorrelationDecay_restrictIccVolume_betaMapI (b := 2) (by decide)
  have hf_lip : IsPiecewiseLipschitz (id : I → I) := by
    rw [isPiecewiseLipschitz_iff]
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
      Set.sUnion_singleton _, fun s hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨Set.ordConnected_univ, 1, lipschitzOnWith_univ.mpr LipschitzWith.id⟩
  have hf_mono : IsPiecewiseMonotone (id : I → I) := by
    rw [isPiecewiseMonotone_iff]
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
      Set.sUnion_singleton _, fun s hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨Set.ordConnected_univ, Or.inl (monotone_id.monotoneOn _)⟩
  have hsupp : ∀ᵐ x ∂restrictIccVolume, id x ∈ restrictIccVolume.support :=
    Eventually.of_forall fun x ↦ by rw [support_restrictIccVolume]; exact Set.mem_univ _
  have hψ_pos : ∀ n : ℕ, 0 < ψ n := fun _ ↦ by dsimp [ψ]; positivity
  have hM : ∀ n : ℕ, M n ∈ Set.Ioo 0 1 := fun n ↦ by
    dsimp [M]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hM_div : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal)) Filter.atTop = ⊤ := by
    have heq : M = fun n : ℕ ↦ (1 / 3 : ℝ) / ((n : ℝ) + 2) := by
      ext n
      dsimp [M]
      exact (div_div 1 3 ((n : ℝ) + 2)).symm
    rw [heq]
    exact limsup_const_div_add_two_eq_top (by norm_num)
  have hψ_sum : Summable (fun n : ℕ ↦ ψ n ^ (1 : ℝ)) := by
    have heq : (fun n : ℕ ↦ ψ n ^ (1 : ℝ)) = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
      ext n
      dsimp [ψ]
      rw [Real.rpow_one, pow_succ']
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnull : restrictIccVolume (metricRecurrenceSet (betaMapI 2) ψ id) = 0 :=
    measure_metricRecurrenceSet_eq_zero_of_ahlfors hT ⟨by norm_num, by norm_num⟩ hp
      isAhlforsRegular_restrictIccVolume hf_lip hf_mono hψ_pos hψ_sum
  have hp' : HasL1BVCorrelationDecay restrictIccVolume (betaMapI 2)
      (fun n ↦ 2 * (1 / 2 : ℝ) ^ n) := by
    simpa only [one_div, Nat.cast_ofNat] using hp
  exact ⟨restrictIccVolume, inferInstance, betaMapI 2, 2, 1 / 2, 1, ψ, M, id, by norm_num,
    ⟨by norm_num, by norm_num⟩, hT, hp', isAhlforsRegular_restrictIccVolume, hf_lip, hf_mono,
    hsupp, hψ_pos, hM, hM_div, by rw [hnull]; norm_num⟩

/-- Counterexample showing necessity of the almost-everywhere support hypothesis
`∀ᵐ x ∂μ, f x ∈ μ.support` in the Ahlfors-regular divergence corollary: on
`(middleThirdCantorMeasure, betaMapI 3)` with `f ≡ ⟨1 / 2, _⟩` (constant outside the Cantor
support) and `ψ ≡ 1 / 10`, all other hypotheses including `limsup ∑ ψ(n)^δ = ⊤` hold yet
`middleThirdCantorMeasure (metricRecurrenceSet (betaMapI 3) ψ f) = 0 ≠ 1`. -/
theorem exists_ahlfors_divergent_psi_pow_metricRecurrenceSet_eq_zero :
    ∃ (μ : Measure I) (_ : IsProbabilityMeasure μ) (T : I → I) (C γ δ : ℝ) (ψ : ℕ → ℝ)
      (f : I → I),
      0 < C ∧ γ ∈ Set.Ioo 0 1 ∧
      MeasurePreserving T μ μ ∧
      HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n) ∧
      IsAhlforsRegular μ δ ∧
      IsPiecewiseLipschitz f ∧
      IsPiecewiseMonotone f ∧
      (∀ n, 0 < ψ n) ∧
      (∀ q > 0, Filter.limsup (fun N : ℕ ↦
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, ψ n ^ δ : ℝ) : EReal)) Filter.atTop = ⊤) ∧
      μ (metricRecurrenceSet T ψ f) ≠ 1 := by
  let μ : Measure I := middleThirdCantorMeasure
  let T : I → I := betaMapI 3
  let δ : ℝ := Real.log 2 / Real.log 3
  let ψ : ℕ → ℝ := fun _ ↦ 1 / 10
  let mid : I := ⟨1 / 2, by norm_num⟩
  let f : I → I := fun _ ↦ mid
  have hT := measurePreserving_betaMapI_middleThirdCantorMeasure
  have hp := hasL1BVCorrelationDecay_middleThirdCantorMeasure
  have hμ_reg := isAhlforsRegular_middleThirdCantorMeasure
  obtain ⟨hf_lip, hf_mono⟩ := piecewiseConst_props mid
  have hdiv : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, ψ n ^ δ : ℝ) : EReal)) Filter.atTop = ⊤ := by
    let c₀ : ℝ := (1 / 10 : ℝ) ^ δ
    have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) δ
    have hle : ∀ n : ℕ, c₀ / ((n : ℝ) + 2) ≤ ψ n ^ δ := fun n ↦ by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact div_le_self hc₀.le hge1
    exact limsup_sum_eq_top_of_le hle (limsup_const_div_add_two_eq_top hc₀)
  let E : ℕ → Set I := fun n ↦ T^[n] ⁻¹' Metric.ball mid (1 / 10)
  have hball_zero : μ (Metric.ball mid (1 / 10)) = 0 := by
    let U₀ : Set I := Subtype.val ⁻¹' Set.Ioo (1 / 3) (2 / 3)
    have hU₀_open : IsOpen U₀ := isOpen_Ioo.preimage continuous_subtype_val
    have hU₀_sub : Metric.ball mid (1 / 10) ⊆ U₀ := by
      intro x hx
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hx
      change (x : ℝ) ∈ Set.Ioo (1 / 3) (2 / 3)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hemp : (digitMap 3 0 2 (by decide) (by decide) (by decide)) ⁻¹' U₀ = ∅ := by
      ext ω
      simp only [U₀, Set.mem_preimage, Set.mem_Ioo, coe_digitMap, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]
      have h := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
        (boolDigit_lt (b := 3) (by decide) (by decide))
        (τ := fun _ : Fin 1 ↦ ω 0)
        (show ω ∈ cylSetGen 1 (fun _ : Fin 1 ↦ ω 0) from
          fun k ↦ congrArg ω (congrArg Fin.val (Fin.eq_zero k)))
      rw [← digitSeq_eq_digitSeqGen, cylLeftGen_def, Fin.sum_univ_one] at h
      cases h0 : ω 0
      · simp only [h0, boolDigit_false, Nat.cast_zero, zero_div, zero_add, Fin.val_zero,
          pow_one, Set.mem_Icc] at h
        intro _
        linarith [h.2]
      · simp only [h0, boolDigit_true, Fin.val_zero, zero_add, pow_one, Nat.cast_ofNat,
          Set.mem_Icc] at h
        intro _
        linarith [h.1]
    have hU₀_zero : μ U₀ = 0 := by
      rw [show μ = middleThirdCantorMeasure from rfl, middleThirdCantorMeasure_def,
        symbolicMeasure_def, Measure.map_apply
          (measurable_digitMap 3 0 2 (by decide) (by decide) (by decide)) hU₀_open.measurableSet,
        hemp, measure_empty]
    exact measure_mono_null hU₀_sub hU₀_zero
  have hrec_sub : metricRecurrenceSet T ψ f ⊆ ⋃ n : ℕ, E n := by
    intro x hx
    rw [mem_metricRecurrenceSet_iff, Filter.frequently_atTop] at hx
    obtain ⟨n, -, hn⟩ := hx 0
    exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr hn⟩
  have hrec_zero : μ (metricRecurrenceSet T ψ f) = 0 := by
    refine measure_mono_null hrec_sub (measure_iUnion_null fun n ↦ ?_)
    have hpres := (hT.iterate n).measure_preimage
      (Metric.isOpen_ball (x := mid) (ε := (1 / 10 : ℝ))).measurableSet.nullMeasurableSet
    change μ (E n) = 0
    rw [show E n = T^[n] ⁻¹' Metric.ball mid (1 / 10) from rfl, hpres, hball_zero]
  exact ⟨μ, inferInstance, T, 2, 1 / 2, δ, ψ, f, by norm_num, ⟨by norm_num, by norm_num⟩, hT,
    hp, hμ_reg, hf_lip, hf_mono, fun _ ↦ by dsimp [ψ]; norm_num, hdiv, by rw [hrec_zero]; norm_num⟩

end AhlforsDivergenceErrata

/-! ### Section 2 Exterior-Limit Extension and Section 3 Slice Indicator Counterexamples -/

section Section2And3Errata

/-- Counterexample showing that extending a piecewise Lipschitz and monotone map from
`X₀ = (1 / 4, 1 / 2)` by exterior one-sided limits need not yield a continuous or Lipschitz map:
for `f x = if x < 1 / 2 then 0 else 1`, both exterior limits `lim_{t → (1 / 4)⁻} f(t) = 0` and
`lim_{t → (1 / 2)⁺} f(t) = 1` exist, yet the glued extension `f₀` is neither continuous nor
Lipschitz on `I`. -/
theorem exists_section2_exterior_limit_extension_not_continuous :
    let f : I → I := fun x ↦ if (x : ℝ) < 1 / 2 then 0 else 1
    let a : I := ⟨1 / 4, by norm_num⟩
    let b : I := ⟨1 / 2, by norm_num⟩
    let X₀ : Set I := Set.Ioo a b
    IsPiecewiseLipschitz f ∧
      IsPiecewiseMonotone f ∧
      LipschitzOnWith 0 f X₀ ∧
      MonotoneOn f X₀ ∧
      ∃ la lb : I,
        Tendsto f (𝓝[<] a) (𝓝 la) ∧
        Tendsto f (𝓝[>] b) (𝓝 lb) ∧
        let f₀ : I → I := fun x ↦
          if x ∈ X₀ then f x else if x ≤ a then la else lb
        ¬ Continuous f₀ ∧ ∀ L : ℝ≥0, ¬ LipschitzWith L f₀ := by
  let f : I → I := fun x ↦ if (x : ℝ) < 1 / 2 then 0 else 1
  let a : I := ⟨1 / 4, by norm_num⟩
  let b : I := ⟨1 / 2, by norm_num⟩
  let X₀ : Set I := Set.Ioo a b
  have hf_lt : ∀ {z : I}, (z : ℝ) < 1 / 2 → f z = 0 := fun hz ↦ ite_eq_left hz
  have hf_ge : ∀ {z : I}, 1 / 2 ≤ (z : ℝ) → f z = 1 := fun hz ↦ ite_eq_right (not_lt.mpr hz)
  let S₁ : Set I := {x : I | (x : ℝ) < 1 / 2}
  let S₂ : Set I := {x : I | 1 / 2 ≤ (x : ℝ)}
  have hS_count : ({S₁, S₂} : Set (Set I)).Countable :=
    (Set.toFinite ({S₁, S₂} : Set (Set I))).countable
  have hS_disj : ({S₁, S₂} : Set (Set I)).PairwiseDisjoint id := by
    refine Set.PairwiseDisjoint.insert (Set.pairwiseDisjoint_singleton _ _) fun t ht _ ↦ ?_
    rw [Set.mem_singleton_iff.mp ht, Set.disjoint_left]
    intro x hx1 hx2
    change (x : ℝ) < 1 / 2 at hx1
    change (1 / 2 : ℝ) ≤ x at hx2
    linarith
  have hS_union : ⋃₀ ({S₁, S₂} : Set (Set I)) = Set.univ := by
    ext x
    simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_univ, iff_true,
      Set.mem_ofPred_eq, S₁, S₂]
    exact lt_or_ge (x : ℝ) (1 / 2)
  have hS₁_conn : S₁.OrdConnected :=
    ⟨fun x hx y hy z hz ↦ (Subtype.coe_le_coe.mpr hz.2).trans_lt hy⟩
  have hS₂_conn : S₂.OrdConnected :=
    ⟨fun x hx y hy z hz ↦ hx.trans (Subtype.coe_le_coe.mpr hz.1)⟩
  have hf_lip : IsPiecewiseLipschitz f := by
    rw [isPiecewiseLipschitz_iff]
    refine ⟨{S₁, S₂}, hS_count, hS_disj, hS_union, fun s hs ↦ ?_⟩
    rcases hs with rfl | hs2
    · refine ⟨hS₁_conn, 0, fun x hx y hy ↦ ?_⟩
      rw [hf_lt hx, hf_lt hy]
      simp
    · rw [Set.mem_singleton_iff.mp hs2]
      refine ⟨hS₂_conn, 0, fun x hx y hy ↦ ?_⟩
      rw [hf_ge hx, hf_ge hy]
      simp
  have hf_mono : IsPiecewiseMonotone f := by
    rw [isPiecewiseMonotone_iff]
    refine ⟨{S₁, S₂}, hS_count, hS_disj, hS_union, fun s hs ↦ ?_⟩
    rcases hs with rfl | hs2
    · refine ⟨hS₁_conn, Or.inl fun x hx y hy _ ↦ ?_⟩
      rw [hf_lt hx, hf_lt hy]
    · rw [Set.mem_singleton_iff.mp hs2]
      refine ⟨hS₂_conn, Or.inl fun x hx y hy _ ↦ ?_⟩
      rw [hf_ge hx, hf_ge hy]
  have hf_X₀_lip : LipschitzOnWith 0 f X₀ := fun x hx y hy ↦ by
    rw [hf_lt hx.2, hf_lt hy.2]
    simp
  have hf_X₀_mono : MonotoneOn f X₀ := fun x hx y hy _ ↦ by
    rw [hf_lt hx.2, hf_lt hy.2]
  have hlim_a : Tendsto f (𝓝[<] a) (𝓝 (0 : I)) := by
    have hev : ∀ᶠ x in 𝓝[<] a, f x = 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hf_lt ((Subtype.coe_lt_coe.mpr hx).trans (by norm_num : (a : ℝ) < 1 / 2))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim_b : Tendsto f (𝓝[>] b) (𝓝 (1 : I)) := by
    have hev : ∀ᶠ x in 𝓝[>] b, f x = 1 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hf_ge ((by norm_num : (1 / 2 : ℝ) ≤ b).trans (Subtype.coe_lt_coe.mp hx).le)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  let f₀ : I → I := fun x ↦ if x ∈ X₀ then f x else if x ≤ a then 0 else 1
  have hnot_cont : ¬ Continuous f₀ := by
    intro hcont
    let u : ℕ → I := fun k ↦ ⟨1 / 2 - 1 / ((k : ℝ) + 8), by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 1 / ((k : ℝ) + 8) ≤ 1 / 8 := by gcongr; linarith
      linarith, by
      have : 0 < 1 / ((k : ℝ) + 8) := by positivity
      linarith⟩
    have hu_lim : Tendsto u atTop (𝓝 b) := by
      rw [tendsto_subtype_rng]
      have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 8)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.sub hdiv
      simpa [u, b] using hsub
    have hfu_eq : ∀ k : ℕ, f₀ (u k) = 0 := fun k ↦ by
      have hk_pos : 0 < 1 / ((k : ℝ) + 8) := by positivity
      have hk_le : 1 / ((k : ℝ) + 8) ≤ 1 / 8 := by
        gcongr
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hu_X₀ : u k ∈ X₀ :=
        ⟨Subtype.coe_lt_coe.mp (by change (1 / 4 : ℝ) < 1 / 2 - 1 / ((k : ℝ) + 8); linarith),
         Subtype.coe_lt_coe.mp (by change 1 / 2 - 1 / ((k : ℝ) + 8) < (1 / 2 : ℝ); linarith)⟩
      dsimp only [f₀]
      rw [ite_eq_left hu_X₀, hf_lt hu_X₀.2]
    have hfb_eq : f₀ b = 1 := by
      have hb_not : b ∉ X₀ := fun h ↦ lt_irrefl b h.2
      have hb_not_le : ¬ b ≤ a := by
        rw [← Subtype.coe_le_coe]
        change ¬ (1 / 2 : ℝ) ≤ 1 / 4
        norm_num
      simp [f₀, hb_not, hb_not_le]
    have hlim_zero : Tendsto (fun k ↦ f₀ (u k)) atTop (𝓝 (0 : I)) := by
      simp_rw [hfu_eq]
      exact tendsto_const_nhds
    have hlim_one : Tendsto (fun k ↦ f₀ (u k)) atTop (𝓝 (1 : I)) := by
      have ht := (hcont.continuousAt (x := b)).tendsto.comp hu_lim
      rwa [Function.comp_def, hfb_eq] at ht
    have h01 : (0 : I) = 1 := tendsto_nhds_unique hlim_zero hlim_one
    have h01r : (0 : ℝ) = 1 := congrArg Subtype.val h01
    norm_num at h01r
  exact ⟨hf_lip, hf_mono, hf_X₀_lip, hf_X₀_mono, 0, 1, hlim_a, hlim_b, hnot_cont,
    fun L hL ↦ hnot_cont hL.continuous⟩

/-- Counterexample showing that `approxTargetIndicator μ m f k (x, y)` need not equal the
`{0, 1}`-valued slice indicator `{z | dist (f z) y < targetRadius μ m (f z)}.indicator 1 x` at
finite `k`: for `(restrictIccVolume, id)`, `m = 1 / 2`, `k = 1`, and `x = y = 1 / 2`, we have
`(x, y) ∈ targetOpenRegion` yet
`approxTargetIndicator restrictIccVolume (1 / 2) id 1 (1 / 2, 1 / 2) ≤ 1 / 4 < 1`. -/
theorem approxTargetIndicator_slice_ne_indicator :
    let μ : Measure I := restrictIccVolume
    let m : ℝ := 1 / 2
    let f : I → I := id
    let k : ℕ := 1
    let x : I := ⟨1 / 2, by norm_num⟩
    let y : I := ⟨1 / 2, by norm_num⟩
    HasBallRadiusProperty μ ∧
      m ∈ Set.Ioo 0 1 ∧
      (x, y) ∈ targetOpenRegion μ m f ∧
      dist (f x) y < targetRadius μ m (f x) ∧
      approxTargetIndicator μ m f k (x, y) ≤ 1 / 4 ∧
      approxTargetIndicator μ m f k (x, y) ≠
        ({z : I | dist (f z) y < targetRadius μ m (f z)}.indicator (1 : I → ℝ) x) := by
  let μ : Measure I := restrictIccVolume
  let m : ℝ := 1 / 2
  let f : I → I := id
  let k : ℕ := 1
  let x : I := ⟨1 / 2, by norm_num⟩
  let y : I := ⟨1 / 2, by norm_num⟩
  have hμ := hasBallRadiusProperty_restrictIccVolume
  have hm : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrad_pos : 0 < targetRadius μ m (f x) := (targetRadius_mem_Ioo hμ hm (f x)).1
  have hdist0 : dist (f x) y < targetRadius μ m (f x) := by
    simpa [f, x, y] using hrad_pos
  have hmem_Y : (x, y) ∈ targetOpenRegion μ m f := by
    rwa [mem_targetOpenRegion_iff, Metric.mem_ball, dist_comm]
  have hrad_le : targetRadius μ m (f x) ≤ 1 / 4 := by
    have hball_ge : ENNReal.ofReal m ≤ μ (Metric.ball (f x) (1 / 4)) := by
      rw [show μ = restrictIccVolume from rfl,
        restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
      have heq : ENNReal.ofReal m = volume (Set.Ioo (1 / 4 : ℝ) (3 / 4)) := by
        rw [Real.volume_Ioo]
        norm_num [m]
      rw [heq]
      refine measure_mono fun t ht ↦ ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      change -(1 / 4 : ℝ) < t - (1 / 2 : ℝ) ∧ t - (1 / 2 : ℝ) < 1 / 4
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact targetRadius_le_of_le_measure_ball hμ hm hball_ge
  let q : I × I := (⟨1 / 2, by norm_num⟩, ⟨3 / 4, by norm_num⟩)
  have hq_notMem : q ∈ (targetOpenRegion μ m f)ᶜ := by
    rw [Set.mem_compl_iff, mem_targetOpenRegion_iff, Metric.mem_ball, not_lt]
    have hdist_q : dist q.2 (f q.1) = 1 / 4 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(3 / 4 : ℝ) - 1 / 2| = 1 / 4
      norm_num
    rw [hdist_q]
    exact hrad_le
  have hinf_le : Metric.infDist (x, y) (targetOpenRegion μ m f)ᶜ ≤ 1 / 4 := by
    have hdist_xq : dist (x, y) q = 1 / 4 := by
      rw [Prod.dist_eq, show dist x q.1 = 0 by simp [x, q],
        show dist y q.2 = 1 / 4 by
          rw [Subtype.dist_eq, Real.dist_eq]
          change |(1 / 2 : ℝ) - 3 / 4| = 1 / 4
          norm_num]
      norm_num
    exact (Metric.infDist_le_dist_of_mem hq_notMem).trans_eq hdist_xq
  have happrox_le : approxTargetIndicator μ m f k (x, y) ≤ 1 / 4 := by
    rw [approxTargetIndicator_eq_min_infDist_compl hμ hm continuous_id k (x, y)]
    refine (min_le_right _ _).trans ?_
    simpa [k] using hinf_le
  have hind_eq : ({z : I | dist (f z) y < targetRadius μ m (f z)}.indicator (1 : I → ℝ) x) = 1 :=
    Set.indicator_of_mem hdist0 (1 : I → ℝ)
  have hne : approxTargetIndicator μ m f k (x, y) ≠
      ({z : I | dist (f z) y < targetRadius μ m (f z)}.indicator (1 : I → ℝ) x) := by
    rw [hind_eq]
    linarith
  exact ⟨hμ, hm, hmem_Y, hdist0, happrox_le, hne⟩

end Section2And3Errata

end Papers.arxiv_2301_04736

