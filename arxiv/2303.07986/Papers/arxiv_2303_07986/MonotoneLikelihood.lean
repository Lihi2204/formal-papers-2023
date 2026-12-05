module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Vexler, Alan D. Hutson, "A
   Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric
   Applications", arXiv:2303.07986, https://arxiv.org/abs/2303.07986. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07986.SufficiencyPower

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Monotone Likelihood-Ratio Transformations Under Ancillary Independence

Formalizes the theoretical support in Section 3.2 (`\label{pr6}`, with Appendix proof at
`Paper.tex:1057-1114`) of Albert Vexler and Alan D. Hutson, *"A Characterization of Most(More)
Powerful Test Statistics with Simple Nonparametric Applications"*, `arXiv:2303.07986`, verified
under standard Lean axioms:

## Main declarations

- `Papers.arxiv_2303_07986.hasDerivAt_comp_inv_self_ratio`: inverse-transformation cumulative
  distribution derivative formula $f_k^{Y_N}(u) = f_k^Y(W(u)) W'(u)$ and identity likelihood ratio
  $f_1^{Y_N}(u) / f_0^{Y_N}(u) = u$.
- `Papers.arxiv_2303_07986.isCalibratedStat_likelihoodRatio_comp`: pushforward likelihood-ratio
  self-calibration (`IsCalibratedStat P₀ P₁ (L ∘ Y)`) whenever $Y_* P_1 = L \cdot Y_* P_0$.
- `Papers.arxiv_2303_07986.proposition_3_1_joint_density`: when $A$ is ancillary and independent
  of $T_N$ under both $P_0$ and $P_1$ and $T = \psi(T_N, A)$, the joint pushforward Radon–Nikodym
  derivative of $(T_N, T)$ depends only on the first coordinate and $(L \circ T_N, T)$ is jointly
  calibrated.
- `Papers.arxiv_2303_07986.proposition_3_1_monotone`,
  `Papers.arxiv_2303_07986.proposition_3_1_antitone`: comparative power dominance of $T_N$ (for
  monotone $L$) and $-T_N$ (for antitone $L$) over $T = \psi(T_N, A)$.

## Source correspondence

- `Paper.tex` lines 435–463 and lines 1057–1114
  (Appendix proof of Proposition 3.1).

## Formalization Notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07986

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section TheoreticalSupport

/-- Under a differentiable inverse transformation $W$ of a likelihood ratio $L = f_1 / f_0$
satisfying $L(W(u)) = u$, the transformed cumulative distribution functions $u \mapsto F_k(W(u))$
($k \in \{0, 1\}$) have derivatives $f_k(W(u)) W'(u)$ whose ratio at any point with
$f_0(W(u)) \neq 0$ and $W'(u) \neq 0$ equals $u$. -/
theorem hasDerivAt_comp_inv_self_ratio {F₀ F₁ f₀ f₁ L W : ℝ → ℝ} {u w' : ℝ}
    (hF₀ : HasDerivAt F₀ (f₀ (W u)) (W u)) (hF₁ : HasDerivAt F₁ (f₁ (W u)) (W u))
    (hW : HasDerivAt W w' u) (hL_def : L (W u) = f₁ (W u) / f₀ (W u))
    (hLW : L (W u) = u) (hw'_ne : w' ≠ 0) :
    HasDerivAt (F₀ ∘ W) (f₀ (W u) * w') u ∧
    HasDerivAt (F₁ ∘ W) (f₁ (W u) * w') u ∧
    (f₁ (W u) * w') / (f₀ (W u) * w') = u := by
  refine ⟨hF₀.comp u hW, hF₁.comp u hW, ?_⟩
  rw [mul_div_mul_right _ _ hw'_ne, ← hL_def, hLW]

/-- Pushforward likelihood-ratio self-calibration: if $Y_* P_1 = L \cdot Y_* P_0$ with $L \ge 0$
measurable, then $Y_N = L \circ Y$ satisfies `IsCalibratedStat P₀ P₁ (L ∘ Y)`. -/
theorem isCalibratedStat_likelihoodRatio_comp {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {Y : Ω → ℝ} {L : ℝ → ℝ}
    (hY : Measurable Y) (hL_meas : Measurable L) (hL_nonneg : ∀ u, 0 ≤ L u)
    (hmap : P₁.map Y = (P₀.map Y).withDensity (fun u ↦ ENNReal.ofReal (L u))) :
    IsCalibratedStat P₀ P₁ (L ∘ Y) := by
  have hcal := isCalibratedStat_of_withDensity hmap hL_meas (ae_of_all _ hL_nonneg)
  rw [isCalibratedStat_iff, ← Measure.map_map hL_meas hY, ← Measure.map_map hL_meas hY]
  exact isCalibratedStat_iff.mp hcal

private lemma map_withDensity_comp_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs,
    lintegral_map (hg.indicator hs) hf]
  congr 1 with x

private lemma withDensity_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) [IsFiniteMeasure (μ.withDensity f)] :
    (μ.withDensity f).prod ν = (μ.prod ν).withDensity (fun p ↦ f p.1) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ (hs.prod ht),
    setLIntegral_prod (fun p : α × β ↦ f p.1) (hf.comp measurable_fst).aemeasurable.restrict]
  simp_rw [setLIntegral_const, lintegral_mul_const _ hf]

/-- Joint pushforward Radon–Nikodym factorization under ancillary independence: if $A$ is ancillary
and independent of $T_N$ under both $P_0$ and $P_1$, $T = \psi(T_N, A)$, and
$(T_N)_* P_1 = L \cdot (T_N)_* P_0$ with $L \ge 0$ measurable, then
$(T_N, T)_* P_1 = L(u) \cdot (T_N, T)_* P_0$ and $(L \circ T_N, T)$ is jointly calibrated. -/
theorem proposition_3_1_joint_density {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T_N : Ω → ℝ} {A : Ω → E} {ψ : ℝ → E → ℝ} {L : ℝ → ℝ}
    (hT_N : Measurable T_N) (hA : Measurable A) (hψ : Measurable (Function.uncurry ψ))
    (hanc : IsAncillaryStat P₀ P₁ A)
    (hind₀ : IndepFun T_N A P₀) (hind₁ : IndepFun T_N A P₁)
    (hL_meas : Measurable L) (hL_nonneg : ∀ u, 0 ≤ L u)
    (hmap_TN : P₁.map T_N = (P₀.map T_N).withDensity (fun u ↦ ENNReal.ofReal (L u))) :
    P₁.map (fun ω ↦ (T_N ω, ψ (T_N ω) (A ω))) =
      (P₀.map (fun ω ↦ (T_N ω, ψ (T_N ω) (A ω)))).withDensity
        (fun p ↦ ENNReal.ofReal (L p.1)) ∧
    IsJointlyCalibratedStat P₀ P₁ (L ∘ T_N) (fun ω ↦ ψ (T_N ω) (A ω)) := by
  have hm_L : Measurable (fun u : ℝ ↦ ENNReal.ofReal (L u)) := hL_meas.ennreal_ofReal
  have hP₀T : IsProbabilityMeasure (P₀.map T_N) :=
    (Measure.isProbabilityMeasure_map_iff hT_N.aemeasurable).mpr inferInstance
  have hP₁T : IsProbabilityMeasure (P₁.map T_N) :=
    (Measure.isProbabilityMeasure_map_iff hT_N.aemeasurable).mpr inferInstance
  have hP₀A : IsProbabilityMeasure (P₀.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have hfin_dens : IsFiniteMeasure ((P₀.map T_N).withDensity (fun u ↦ ENNReal.ofReal (L u))) := by
    rw [← hmap_TN]; infer_instance
  have hpair_prod : P₁.map (fun ω ↦ (T_N ω, A ω)) =
      (P₀.map (fun ω ↦ (T_N ω, A ω))).withDensity (fun p : ℝ × E ↦ ENNReal.ofReal (L p.1)) := by
    rw [hind₁.map_prod_eq_prod_map_map hT_N.aemeasurable hA.aemeasurable,
      hind₀.map_prod_eq_prod_map_map hT_N.aemeasurable hA.aemeasurable,
      hmap_TN, isAncillaryStat_iff.mp hanc, withDensity_prod_left _ _ hm_L]
  let Φ : ℝ × E → ℝ × ℝ := fun p ↦ (p.1, ψ p.1 p.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk hψ
  have hcomp : ∀ P : Measure Ω,
      P.map (fun ω ↦ (T_N ω, ψ (T_N ω) (A ω))) = (P.map (fun ω ↦ (T_N ω, A ω))).map Φ :=
    fun P ↦ by rw [Measure.map_map hΦ (hT_N.prodMk hA)]; rfl
  have hjoint_dens : P₁.map (fun ω ↦ (T_N ω, ψ (T_N ω) (A ω))) =
      (P₀.map (fun ω ↦ (T_N ω, ψ (T_N ω) (A ω)))).withDensity
        (fun p ↦ ENNReal.ofReal (L p.1)) := by
    rw [hcomp P₁, hcomp P₀, hpair_prod]
    exact map_withDensity_comp_meas _ hΦ (hL_meas.comp measurable_fst).ennreal_ofReal
  refine ⟨hjoint_dens, ?_⟩
  let Ψ : ℝ × ℝ → ℝ × ℝ := Prod.map L id
  have hΨ : Measurable Ψ := hL_meas.prodMap measurable_id
  have hT_meas : Measurable (fun ω ↦ ψ (T_N ω) (A ω)) := hψ.comp (hT_N.prodMk hA)
  have hcomp₂ : ∀ P : Measure Ω,
      P.map (fun ω ↦ ((L ∘ T_N) ω, ψ (T_N ω) (A ω))) =
        (P.map (fun ω ↦ (T_N ω, ψ (T_N ω) (A ω)))).map Ψ :=
    fun P ↦ by rw [Measure.map_map hΨ (hT_N.prodMk hT_meas)]; rfl
  rw [isJointlyCalibratedStat_iff, hcomp₂ P₁, hcomp₂ P₀, hjoint_dens,
    ← map_withDensity_comp_meas _ hΨ ((measurable_fst.max measurable_const).ennreal_ofReal)]
  congr 1
  refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
  change ENNReal.ofReal (L p.1) = ENNReal.ofReal (max (L p.1) 0)
  rw [max_eq_left (hL_nonneg p.1)]

private lemma monotone_sub_mul_indicator_nonneg {L : ℝ → ℝ} (hL : Monotone L) (C t : ℝ)
    {S : Set ℝ} (hS_lo : ∀ {u}, u ∉ S → u ≤ C) (hS_hi : ∀ {u}, u ∈ S → C ≤ u)
    {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    0 ≤ (L t - L C) * (S.indicator (1 : ℝ → ℝ) t - δ) := by
  rcases lt_trichotomy (L t) (L C) with hlt | heq | hgt
  · have hnot : t ∉ S := fun ht ↦ not_lt_of_ge (hL (hS_hi ht)) hlt
    rw [indicator_of_notMem hnot, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (neg_nonpos.mpr hδ.1)
  · rw [heq, sub_self, zero_mul]
  · have ht : t ∈ S := by_contra fun hnot ↦ not_lt_of_ge (hL (hS_lo hnot)) hgt
    rw [indicator_of_mem ht, Pi.one_apply]
    exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hδ.2)

private lemma tail_domination_of_monotone_lr {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsFiniteMeasure P₀]
    {T_N : Ω → ℝ} {L : ℝ → ℝ} (hLT_int : Integrable (L ∘ T_N) P₀)
    (hL_nonneg : ∀ u, 0 ≤ L u)
    {S₁ S₂ : Set Ω} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hrep₁ : P₁.real S₁ = ∫ ω in S₁, (L ∘ T_N) ω ∂P₀)
    (hrep₂ : P₁.real S₂ = ∫ ω in S₂, (L ∘ T_N) ω ∂P₀)
    (C : ℝ) (h₀ : P₀.real S₂ ≤ P₀.real S₁)
    (hpt : ∀ ω, 0 ≤ ((L ∘ T_N) ω - L C) * (S₁.indicator (1 : Ω → ℝ) ω - S₂.indicator 1 ω)) :
    P₁.real S₂ ≤ P₁.real S₁ := by
  have hnonneg : 0 ≤ ∫ ω, ((L ∘ T_N) ω - L C) *
      (S₁.indicator (1 : Ω → ℝ) ω - S₂.indicator 1 ω) ∂P₀ := integral_nonneg hpt
  have hint_prod : ∀ {S : Set Ω}, MeasurableSet S →
      Integrable (fun ω ↦ S.indicator (1 : Ω → ℝ) ω * (L ∘ T_N) ω) P₀ := fun hS ↦
    hLT_int.bdd_mul (isRandomizedTest_indicator_one hS).measurable.aestronglyMeasurable
      (ae_of_all P₀ fun ω ↦ by
        rw [Real.norm_of_nonneg ((isRandomizedTest_indicator_one hS).nonneg ω)]
        exact (isRandomizedTest_indicator_one hS).le_one ω)
  have hi1 := hint_prod hS₁
  have hi2 := hint_prod hS₂
  have hj1 := (isRandomizedTest_indicator_one hS₁).integrable P₀
  have hj2 := (isRandomizedTest_indicator_one hS₂).integrable P₀
  have hexp : (fun ω ↦ ((L ∘ T_N) ω - L C) * (S₁.indicator (1 : Ω → ℝ) ω - S₂.indicator 1 ω)) =
      fun ω ↦ (S₁.indicator (1 : Ω → ℝ) ω * (L ∘ T_N) ω -
        S₂.indicator (1 : Ω → ℝ) ω * (L ∘ T_N) ω) -
        L C * (S₁.indicator (1 : Ω → ℝ) ω - S₂.indicator 1 ω) := by
    ext ω; ring
  have hind_mul : ∀ (S : Set Ω), MeasurableSet S →
      ∫ ω, S.indicator (1 : Ω → ℝ) ω * (L ∘ T_N) ω ∂P₀ = ∫ ω in S, (L ∘ T_N) ω ∂P₀ :=
    fun S hS ↦ by
      rw [← integral_indicator hS]
      congr 1 with ω; by_cases hω : ω ∈ S <;> simp [hω]
  have hi12 : Integrable (fun ω ↦ S₁.indicator (1 : Ω → ℝ) ω * (L ∘ T_N) ω -
      S₂.indicator (1 : Ω → ℝ) ω * (L ∘ T_N) ω) P₀ := hi1.sub hi2
  have hj12 : Integrable (fun ω ↦ S₁.indicator (1 : Ω → ℝ) ω - S₂.indicator 1 ω) P₀ :=
    hj1.sub hj2
  rw [hexp, integral_sub hi12 (hj12.const_mul (L C)), integral_sub hi1 hi2,
    integral_const_mul, integral_sub hj1 hj2, integral_indicator_one hS₁,
    integral_indicator_one hS₂, hind_mul S₁ hS₁, hind_mul S₂ hS₂, ← hrep₁, ← hrep₂] at hnonneg
  linarith [mul_nonneg (hL_nonneg C) (sub_nonneg.mpr h₀)]

/-- If $A$ is ancillary and independent of $T_N$ under both $P_0$ and $P_1$, $T = \psi(T_N, A)$,
and $(T_N)_* P_1 = L \cdot (T_N)_* P_0$ with $L \ge 0$ monotone nondecreasing, then $T_N$ is more
powerful than $T$ (`IsMorePowerfulStat P₀ P₁ T_N (fun ω ↦ ψ (T_N ω) (A ω))`). -/
theorem proposition_3_1_monotone {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T_N : Ω → ℝ} {A : Ω → E} {ψ : ℝ → E → ℝ} {L : ℝ → ℝ}
    (hT_N : Measurable T_N) (hA : Measurable A) (hψ : Measurable (Function.uncurry ψ))
    (hanc : IsAncillaryStat P₀ P₁ A)
    (hind₀ : IndepFun T_N A P₀) (hind₁ : IndepFun T_N A P₁)
    (hL_meas : Measurable L) (hL_nonneg : ∀ u, 0 ≤ L u) (hL_mono : Monotone L)
    (hmap_TN : P₁.map T_N = (P₀.map T_N).withDensity (fun u ↦ ENNReal.ofReal (L u))) :
    IsMorePowerfulStat P₀ P₁ T_N (fun ω ↦ ψ (T_N ω) (A ω)) := by
  let T : Ω → ℝ := fun ω ↦ ψ (T_N ω) (A ω)
  have hT : Measurable T := hψ.comp (hT_N.prodMk hA)
  obtain ⟨hjoint_dens, _⟩ :=
    proposition_3_1_joint_density hT_N hA hψ hanc hind₀ hind₁ hL_meas hL_nonneg hmap_TN
  have hLT_int : Integrable (L ∘ T_N) P₀ := by
    have hL_int : Integrable L (P₀.map T_N) := by
      refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
      have h_enorm : (fun u ↦ ‖L u‖ₑ) = fun u ↦ ENNReal.ofReal (L u) :=
        funext fun u ↦ Real.eNorm_of_nonneg (hL_nonneg u)
      rw [HasFiniteIntegral, h_enorm, ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ, ← hmap_TN]
      exact measure_lt_top _ _
    exact (integrable_map_measure hL_meas.aestronglyMeasurable hT_N.aemeasurable).mp hL_int
  have hrep : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      P₁.real ((fun ω ↦ (T_N ω, T ω)) ⁻¹' B) =
        ∫ ω in (fun ω ↦ (T_N ω, T ω)) ⁻¹' B, (L ∘ T_N) ω ∂P₀ := fun B hB ↦ by
    have hm_pair : Measurable (fun ω ↦ (T_N ω, T ω)) := hT_N.prodMk hT
    have hm_fst : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (L p.1)) :=
      (hL_meas.comp measurable_fst).ennreal_ofReal
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ × ℝ → ℝ) p * L p.1) :=
      (measurable_one.indicator hB).mul (hL_meas.comp measurable_fst)
    have hae : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (L p.1)).toReal • B.indicator (1 : ℝ × ℝ → ℝ) p) =
        fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ × ℝ → ℝ) p * L p.1 := funext fun p ↦ by
      rw [ENNReal.toReal_ofReal (hL_nonneg p.1), smul_eq_mul, mul_comm]
    rw [← map_measureReal_apply hm_pair hB, ← integral_indicator_one hB, hjoint_dens,
      integral_withDensity_eq_integral_toReal_smul hm_fst
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _,
      hae, integral_map hm_pair.aemeasurable hm_prod.aestronglyMeasurable,
      ← integral_indicator (hm_pair hB)]
    congr 1 with ω; by_cases hω : (T_N ω, T ω) ∈ B <;> simp [hω]
  have hrep_fst : ∀ S : Set ℝ, MeasurableSet S →
      P₁.real (T_N ⁻¹' S) = ∫ ω in T_N ⁻¹' S, (L ∘ T_N) ω ∂P₀ := fun S hS ↦ by
    have hpre : (fun ω ↦ (T_N ω, T ω)) ⁻¹' (S ×ˢ (univ : Set ℝ)) = T_N ⁻¹' S := by ext ω; simp
    rw [← hpre, hrep _ (hS.prod MeasurableSet.univ), hpre]
  have hrep_snd : ∀ S : Set ℝ, MeasurableSet S →
      P₁.real (T ⁻¹' S) = ∫ ω in T ⁻¹' S, (L ∘ T_N) ω ∂P₀ := fun S hS ↦ by
    have hpre : (fun ω ↦ (T_N ω, T ω)) ⁻¹' ((univ : Set ℝ) ×ˢ S) = T ⁻¹' S := by ext ω; simp
    rw [← hpre, hrep _ (MeasurableSet.univ.prod hS), hpre]
  have htail : ∀ (C : ℝ) (S₁ S₂ : Set ℝ), MeasurableSet S₁ → MeasurableSet S₂ →
      (∀ {u}, u ∉ S₁ → u ≤ C) → (∀ {u}, u ∈ S₁ → C ≤ u) →
      P₀.real (T ⁻¹' S₂) ≤ P₀.real (T_N ⁻¹' S₁) →
      P₁.real (T ⁻¹' S₂) ≤ P₁.real (T_N ⁻¹' S₁) := fun C S₁ S₂ hS₁ hS₂ hlo hhi h₀ ↦ by
    have hm₁ : MeasurableSet (T_N ⁻¹' S₁) := hT_N hS₁
    have hm₂ : MeasurableSet (T ⁻¹' S₂) := hT hS₂
    refine tail_domination_of_monotone_lr hLT_int hL_nonneg hm₁ hm₂
      (hrep_fst _ hS₁) (hrep_snd _ hS₂) C h₀ fun ω ↦ ?_
    have h := monotone_sub_mul_indicator_nonneg hL_mono C (T_N ω) hlo hhi
      ((isRandomizedTest_indicator_one hm₂).mem_Icc ω)
    by_cases hω : T_N ω ∈ S₁ <;> simpa [hω] using h
  exact ⟨fun C U h₀ ↦ htail C (Ioi C) (Ioi U) measurableSet_Ioi measurableSet_Ioi
      (fun hu ↦ not_lt.mp hu) (fun hu ↦ le_of_lt hu) h₀,
    fun C U h₀ ↦ htail C (Ici C) (Ici U) measurableSet_Ici measurableSet_Ici
      (fun hu ↦ le_of_not_ge hu) (fun hu ↦ hu) h₀⟩

/-- If $A$ is ancillary and independent of $T_N$ under both $P_0$ and $P_1$, $T = \psi(T_N, A)$,
and $(T_N)_* P_1 = L \cdot (T_N)_* P_0$ with $L \ge 0$ antitone (`Antitone L`), then $-T_N$ is more
powerful than $T$ (`IsMorePowerfulStat P₀ P₁ (-T_N) (fun ω ↦ ψ (T_N ω) (A ω))`). -/
theorem proposition_3_1_antitone {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T_N : Ω → ℝ} {A : Ω → E} {ψ : ℝ → E → ℝ} {L : ℝ → ℝ}
    (hT_N : Measurable T_N) (hA : Measurable A) (hψ : Measurable (Function.uncurry ψ))
    (hanc : IsAncillaryStat P₀ P₁ A)
    (hind₀ : IndepFun T_N A P₀) (hind₁ : IndepFun T_N A P₁)
    (hL_meas : Measurable L) (hL_nonneg : ∀ u, 0 ≤ L u) (hL_anti : Antitone L)
    (hmap_TN : P₁.map T_N = (P₀.map T_N).withDensity (fun u ↦ ENNReal.ofReal (L u))) :
    IsMorePowerfulStat P₀ P₁ (-T_N) (fun ω ↦ ψ (T_N ω) (A ω)) := by
  let ψ' : ℝ → E → ℝ := fun u e ↦ ψ (-u) e
  have hψ' : Measurable (Function.uncurry ψ') :=
    hψ.comp ((measurable_neg.comp measurable_fst).prodMk measurable_snd)
  have heq_T : (fun ω ↦ ψ (T_N ω) (A ω)) = fun ω ↦ ψ' ((-T_N) ω) (A ω) := by
    ext ω; simp [ψ']
  rw [heq_T]
  refine proposition_3_1_monotone hT_N.neg hA hψ' hanc
    (hind₀.comp measurable_neg measurable_id) (hind₁.comp measurable_neg measurable_id)
    (hL_meas.comp measurable_neg) (fun u ↦ hL_nonneg (-u))
    (fun u v huv ↦ hL_anti (neg_le_neg huv)) ?_
  have hneg : ∀ P : Measure Ω, P.map (-T_N) = (P.map T_N).map Neg.neg := fun P ↦ by
    rw [Measure.map_map measurable_neg hT_N]; rfl
  rw [hneg P₁, hneg P₀, hmap_TN,
    ← map_withDensity_comp_meas _ measurable_neg (hL_meas.comp measurable_neg).ennreal_ofReal]
  congr 1
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp [neg_neg]

end TheoreticalSupport

end Papers.arxiv_2303_07986
