module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Cirilo Alvarez, Nilton Rojas,
   "Statistical Hypothesis Testing for Information Value (IV)", arXiv:2309.13183,
   https://arxiv.org/abs/2309.13183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2309_13183.Defs
public import Papers.arxiv_2309_13183.MultinomialCLT
public import Papers.arxiv_2309_13183.VarianceIdentities

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Normality for Empirical Jeffreys Divergence

This module formalizes the two-sample asymptotic normality theory for the empirical Jeffreys
divergence (Information Value) of two independent multinomial streams in Rojas, Alvarez, and
Rojas (`arXiv:2309.13183`), establishes both fixed-parameter and studentized repaired central
limit theorems without sample-ratio assumptions, and proves compiling disproofs and concrete
counterexamples for the two discrepancies in the source asymptotic normality theorem (in Lean with
standard axioms).

1. **Repaired two-sample asymptotic normality**: proves `stream_jeffreysDiv_asymptotic_normality`
   and its product-filter and plug-in studentized counterparts
   (`stream_jeffreysDiv_asymptotic_normality_prod`,
   `stream_jeffreysDiv_studentized_asymptotic_normality`,
   `stream_jeffreysDiv_studentized_asymptotic_normality_prod`) for arbitrary distinct positive
   simplices with no convergence assumption on `n / (n + m)`.
2. **Discrepancy proofs and concrete witnesses**: proves divergence of `(n * m) / (n + m)` to `+∞`
   (`tendsto_harmonic_atTop`, `no_sequences_tendsto_harmonic_mem_Ioo`), proves that using
   `paperV1` and `paperV2` when `n / (n + m) → γ` converges to a centered Gaussian of variance
   strictly greater than `1` (`paper_variance_clt_ratio_form`,
   `paperV1_studentized_limit_ne_gaussian_zero_one`), gives a two-bin witness
   (`paperV1_two_simplex_discrepancy`), and instantiates the repaired limit theorems on an
   oscillating-ratio example (`exists_stream_jeffreysDiv_asymptotic_normality_witness`).

## Main declarations

- `Papers.arxiv_2309_13183.stream_jeffreysDiv_asymptotic_normality`,
  `Papers.arxiv_2309_13183.stream_jeffreysDiv_asymptotic_normality_prod`,
  `Papers.arxiv_2309_13183.stream_jeffreysDiv_studentized_asymptotic_normality`,
  `Papers.arxiv_2309_13183.stream_jeffreysDiv_studentized_asymptotic_normality_prod`.
- `Papers.arxiv_2309_13183.harmonic_ge_one_of_two_le`,
  `Papers.arxiv_2309_13183.tendsto_harmonic_atTop`,
  `Papers.arxiv_2309_13183.no_sequences_tendsto_harmonic_mem_Ioo`,
  `Papers.arxiv_2309_13183.paper_variance_clt_ratio_form`,
  `Papers.arxiv_2309_13183.paperV1_studentized_limit_ne_gaussian_zero_one`,
  `Papers.arxiv_2309_13183.paperV1_two_simplex_discrepancy`,
  `Papers.arxiv_2309_13183.exists_stream_jeffreysDiv_asymptotic_normality_witness`.

## Source correspondence

Corresponds to `sample.tex`:
- Section 2 (asymptotic normality theorem and displayed variance formulas, lines 183–199) and
  Appendix A2 (proof of asymptotic normality, lines 404–454).

## Formalization Notes

1. In `sample.tex` (lines 184 and 449), the asymptotic normality theorem assumes
   `(n * m) / (n + m) → γ ∈ (0, 1)` as `(n, m) → (+∞, +∞)`. In fact `(n * m) / (n + m) → +∞`
   for any `n, m → +∞` (`tendsto_harmonic_atTop`, `no_sequences_tendsto_harmonic_mem_Ioo`), and
   no ratio convergence hypothesis is needed in the repaired theorem.
2. In `sample.tex` (lines 190–196 and 431–443), `paperV1` and `paperV2` omit the cross-covariance
   `2 * jeffreysDivReal p q`, so whenever `p ≠ q` and `n / (n + m) → γ` the paper's fixed and
   studentized statistics converge to a centered Gaussian of variance strictly exceeding `1` rather
   than `gaussianReal 0 1` (`paper_variance_clt_ratio_form`,
   `paperV1_studentized_limit_ne_gaussian_zero_one`, `paperV1_two_simplex_discrepancy`).
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_13183

/-! ### Repaired independent two-sample asymptotic normality -/

section RepairedAsymptoticNormality

private def jeffreysVec {r : ℕ} (z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ j : Fin r, jeffreysScalarPhi (z.1 j) (z.2 j)

private lemma jeffreysVec_streamFreqVec {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) :
    jeffreysVec (streamFreqVec n x, streamFreqVec m y) = streamJeffreysDiv n m x y := by
  simp only [jeffreysVec, streamJeffreysDiv_def, jeffreysScalarPhi_def, streamFreqVec_apply]

private lemma jeffreysVec_pVec {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    jeffreysVec (pVec p, pVec q) = jeffreysDivReal p q := by
  simp only [jeffreysVec, jeffreysDivReal_def, jeffreysScalarPhi_def, pVec_apply]

private lemma hasFDerivAt_jeffreysScalarPhi {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ jeffreysScalarPhi z.1 z.2)
      ((1 + Real.log (x₀ / y₀) - y₀ / x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 + Real.log (y₀ / x₀) - x₀ / y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y₀) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) :=
    hasFDerivAt_snd
  have hlog1 : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.log z.1)
      (x₀⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y₀) :=
    HasDerivAt.comp_hasFDerivAt (x₀, y₀) (Real.hasDerivAt_log hx₀.ne') hfst
  have hlog2 : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.log z.2)
      (y₀⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) :=
    HasDerivAt.comp_hasFDerivAt (x₀, y₀) (Real.hasDerivAt_log hy₀.ne') hsnd
  have hmul := (hfst.sub hsnd).mul (hlog1.sub hlog2)
  have hevent : (fun z : ℝ × ℝ ↦ jeffreysScalarPhi z.1 z.2) =ᶠ[𝓝 (x₀, y₀)]
      fun z ↦ (z.1 - z.2) * (Real.log z.1 - Real.log z.2) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx₀, hy₀⟩] with z hz
    rw [jeffreysScalarPhi_def, Real.log_div hz.1.ne' hz.2.ne']
  refine (hmul.congr_of_eventuallyEq hevent).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Pi.sub_apply, smul_eq_mul]
  rw [Real.log_div hx₀.ne' hy₀.ne', Real.log_div hy₀.ne' hx₀.ne']
  field_simp [hx₀.ne', hy₀.ne']
  ring

private lemma hasFDerivAt_jeffreysVec {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    HasFDerivAt (jeffreysVec (r := r))
      ((innerSL ℝ (jeffreysGradP p q)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin r))) +
        (innerSL ℝ (jeffreysGradP q p)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin r))))
      (pVec p, pVec q) := by
  let projPair : Fin r → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ × ℝ :=
    fun j ↦
      ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ _ _))
  have hterm (j : Fin r) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
          jeffreysScalarPhi (z.1 j) (z.2 j))
        (((1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) -
              (q.weights j : ℝ) / (p.weights j : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (1 + Real.log ((q.weights j : ℝ) / (p.weights j : ℝ)) -
              (p.weights j : ℝ) / (q.weights j : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (projPair j))
        (pVec p, pVec q) := by
    change HasFDerivAt ((fun z : ℝ × ℝ ↦ jeffreysScalarPhi z.1 z.2) ∘ projPair j) _ (pVec p, pVec q)
    exact (hasFDerivAt_jeffreysScalarPhi (hp j) (hq j)).comp
      (pVec p, pVec q) (projPair j).hasFDerivAt
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [sum_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, jeffreysGradP_apply, projPair]
  rw [Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma map_prod_fst_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure ν]
    {f : Ω₁ → E} (hf : AEMeasurable f μ) :
    (μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ f ω.1) = μ.map f := by
  have hmp := measurePreserving_fst (μ := μ) (ν := ν)
  have hf' : AEMeasurable f ((μ.prod ν).map Prod.fst) := by rwa [hmp.map_eq]
  change (μ.prod ν).map (f ∘ Prod.fst) = μ.map f
  rw [← AEMeasurable.map_map_of_aemeasurable hf' measurable_fst.aemeasurable, hmp.map_eq]

private lemma map_prod_snd_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : Ω₂ → E} (hg : AEMeasurable g ν) :
    (μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ g ω.2) = ν.map g := by
  have hmp := measurePreserving_snd (μ := μ) (ν := ν)
  have hg' : AEMeasurable g ((μ.prod ν).map Prod.snd) := by rwa [hmp.map_eq]
  change (μ.prod ν).map (g ∘ Prod.snd) = ν.map g
  rw [← AEMeasurable.map_map_of_aemeasurable hg' measurable_snd.aemeasurable, hmp.map_eq]

private lemma aemeasurable_prod_fst_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure ν] {f : Ω₁ → E} (hf : AEMeasurable f μ) :
    AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (μ.prod ν) :=
  hf.comp_quasiMeasurePreserving (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving

private lemma aemeasurable_prod_snd_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : Ω₂ → E} (hg : AEMeasurable g ν) :
    AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ g ω.2) (μ.prod ν) :=
  hg.comp_quasiMeasurePreserving (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving

private lemma measureReal_prod_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure ν] (S : Set Ω₁) :
    (μ.prod ν).real {ω : Ω₁ × Ω₂ | ω.1 ∈ S} = μ.real S := by
  have heq : {ω : Ω₁ × Ω₂ | ω.1 ∈ S} = S ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  rw [heq, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

private lemma measureReal_prod_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Set Ω₂) :
    (μ.prod ν).real {ω : Ω₁ × Ω₂ | ω.2 ∈ T} = ν.real T := by
  have heq : {ω : Ω₁ × Ω₂ | ω.2 ∈ T} = Set.univ ×ˢ T := by ext ⟨a, b⟩; simp
  rw [heq, measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]

private lemma tendsto_measureReal_dist_const_ge {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i)) {l : Filter ι} {c : ι → ℝ}
    {γ : ℝ} (hc : Tendsto c l (𝓝 γ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real (Set.ofPred fun _ : Ω i ↦ ε ≤ dist (c i) γ)) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.eventually (Metric.ball_mem_nhds γ hε)] with i hi
  have hempty : (Set.ofPred fun _ : Ω i ↦ ε ≤ dist (c i) γ) = ∅ :=
    eq_empty_of_forall_notMem fun _ (hω : ε ≤ dist (c i) γ) ↦
      not_le_of_gt (Metric.mem_ball.mp hi) hω
  rw [hempty, measureReal_empty]

private lemma tendstoInDistribution_const_mul_seq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ}
    {c : ℕ → ℝ} {γ : ℝ} (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) P (gaussianReal 0 1))
    (hc : Tendsto c atTop (𝓝 γ)) :
    TendstoInDistribution (fun n ω ↦ c n * X n ω) atTop (fun x : ℝ ↦ γ * x) P
      (gaussianReal 0 1) :=
  hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := γ) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const)
    (fun _ hε ↦ tendsto_measureReal_dist_const_ge P hc hε)

private lemma tendstoInDistribution_twoSample_linear_comb_gaussianReal_weights {ι : Type*}
    {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {P₁ : (i : ι) → Measure (Ω₁ i)} [∀ i, IsProbabilityMeasure (P₁ i)]
    {P₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (P₂ i)]
    {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ} {U : (i : ι) → Ω₁ i → ℝ}
    {V : (i : ι) → Ω₂ i → ℝ} (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (hsq : ∀ᶠ i in l, a i ^ 2 + b i ^ 2 = 1)
    (hU : TendstoInDistribution U l (id : ℝ → ℝ) P₁ (gaussianReal 0 1))
    (hV : TendstoInDistribution V l (id : ℝ → ℝ) P₂ (gaussianReal 0 1)) :
    TendstoInDistribution (fun i (ω : Ω₁ i × Ω₂ i) ↦ a i * U i ω.1 + b i * V i ω.2) l
      (id : ℝ → ℝ) (fun i ↦ (P₁ i).prod (P₂ i)) (gaussianReal 0 1) := by
  have hW_aem (i : ι) :
      AEMeasurable (fun ω : Ω₁ i × Ω₂ i ↦ a i * U i ω.1 + b i * V i ω.2)
        ((P₁ i).prod (P₂ i)) :=
    ((aemeasurable_prod_fst_comp (hU.forall_aemeasurable i)).const_mul (a i)).add
      ((aemeasurable_prod_snd_comp (hV.forall_aemeasurable i)).const_mul (b i))
  rw [tendstoInDistribution_iff_forall_seq_tendsto hW_aem aemeasurable_id]
  intro s hs
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ hW_aem (s n)) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmem (m : ℕ) : (a (s (ns m)), b (s (ns m))) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨ha _, hb _⟩
  obtain ⟨⟨α, β⟩, -, ms, hms_mono, hms_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  let φ : ℕ → ℕ := fun k ↦ ns (ms k)
  have hsφ : Tendsto (fun k ↦ s (φ k)) atTop l := hs.comp (hns.comp hms_mono.tendsto_atTop)
  have ha_lim : Tendsto (fun k ↦ a (s (φ k))) atTop (𝓝 α) :=
    (continuous_fst.tendsto (α, β)).comp hms_lim
  have hb_lim : Tendsto (fun k ↦ b (s (φ k))) atTop (𝓝 β) :=
    (continuous_snd.tendsto (α, β)).comp hms_lim
  have hsq_one : α ^ 2 + β ^ 2 = 1 := by
    have h_ev : Tendsto (fun k ↦ a (s (φ k)) ^ 2 + b (s (φ k)) ^ 2) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((hsφ.eventually hsq).mono fun k hk ↦ hk.symm)
    exact tendsto_nhds_unique ((ha_lim.pow 2).add (hb_lim.pow 2)) h_ev
  refine ⟨ms, ?_⟩
  have hcf_eq (k : ℕ) :
      charFun (((P₁ (s (φ k))).prod (P₂ (s (φ k)))).map
        (fun ω ↦ a (s (φ k)) * U (s (φ k)) ω.1 + b (s (φ k)) * V (s (φ k)) ω.2)) t =
      charFun ((P₁ (s (φ k))).map (fun ω₁ ↦ a (s (φ k)) * U (s (φ k)) ω₁)) t *
        charFun ((P₂ (s (φ k))).map (fun ω₂ ↦ b (s (φ k)) * V (s (φ k)) ω₂)) t := by
    let f₁ : Ω₁ (s (φ k)) → ℝ := fun ω₁ ↦ a (s (φ k)) * U (s (φ k)) ω₁
    let f₂ : Ω₂ (s (φ k)) → ℝ := fun ω₂ ↦ b (s (φ k)) * V (s (φ k)) ω₂
    have hf₁ : AEMeasurable f₁ (P₁ (s (φ k))) := (hU.forall_aemeasurable (s (φ k))).const_mul _
    have hf₂ : AEMeasurable f₂ (P₂ (s (φ k))) := (hV.forall_aemeasurable (s (φ k))).const_mul _
    have hind := indepFun_prod₀ (μ := P₁ (s (φ k))) (ν := P₂ (s (φ k))) hf₁ hf₂
    have hmul := congrFun (hind.charFun_map_fun_add_eq_mul
      (aemeasurable_prod_fst_comp hf₁) (aemeasurable_prod_snd_comp hf₂)) t
    rwa [Pi.mul_apply, map_prod_fst_comp hf₁, map_prod_snd_comp hf₂] at hmul
  have h1 := (tendstoInDistribution_const_mul_seq (hU.comp_tendsto hsφ) ha_lim).tendsto_charFun t
  have h2 := (tendstoInDistribution_const_mul_seq (hV.comp_tendsto hsφ) hb_lim).tendsto_charFun t
  have htarget :
      charFun ((gaussianReal 0 1).map (fun x : ℝ ↦ α * x)) t *
        charFun ((gaussianReal 0 1).map (fun x : ℝ ↦ β * x)) t =
      charFun (gaussianReal 0 1) t := by
    rw [charFun_map_mul, charFun_map_mul, charFun_gaussianReal, charFun_gaussianReal,
      charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    have hsqC : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = 1 := by exact_mod_cast hsq_one
    push_cast
    linear_combination (-((1 : ℂ) * (t : ℂ) ^ 2) / 2) * hsqC
  exact (htarget ▸ h1.mul h2).congr fun k ↦ (hcf_eq k).symm

private lemma tendstoInDistribution_congr_target {ι E Ω₁ Ω₂ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter ι}
    (hZ₂ : AEMeasurable Z₂ P₂) (hmap : P₁.map Z₁ = P₂.map Z₂)
    (h : TendstoInDistribution X l Z₁ P P₁) :
    TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨h.forall_aemeasurable, hZ₂, hpm ▸ h.tendsto⟩

private lemma exists_eventually_measureReal_norm_ge_lt_of_clt {ι E Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {l : Filter ι}
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} (hXZ : TendstoInDistribution X l Z P P')
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l, (P i).real {ω | R ≤ ‖X i ω‖} < η := by
  have hZ : AEMeasurable Z P' := hXZ.aemeasurable_limit
  let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set E := fun M ↦ {x : E | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab x hx ↦ by
    change ((a : ℝ) + 1) ≤ ‖x‖
    have hbx : ((b : ℝ) + 1) ≤ ‖x‖ := hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hη2)).exists
  have hlimsup :
      (l.limsup fun i ↦ ((⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure E) :
        Measure E) (C M)) ≤ (μZ : Measure E) (C M) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)
  have hlt : (l.limsup fun i ↦ ((P i).map (X i)) (C M)) < ENNReal.ofReal η :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  have hmap : ((P i).map (X i)) (C M) = (P i) {ω | ((M : ℝ) + 1) ≤ ‖X i ω‖} :=
    Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable i) (hC_closed M).measurableSet
  rw [hmap] at hi
  exact ENNReal.toReal_lt_of_lt_ofReal hi

private lemma streamFreqVec_proj_tendstoInDistribution {r : ℕ} {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) :
    TendstoInDistribution
      (fun k x ↦ ⟪√(n k : ℝ) • (streamFreqVec (n k) x - pVec p), jeffreysGradP p q⟫ /
        √(trueV1 p q))
      l (id : ℝ → ℝ)
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)
      (gaussianReal 0 1) := by
  let V : ℝ := trueV1 p q
  have hV : 0 < V := (trueV1_pos_iff hp hq).mpr hpq
  have hCLT := (streamFreqVec_tendstoInDistribution p).comp_tendsto hn
  have hcomp := hCLT.continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin r) ↦ (√V)⁻¹ * ⟪z, jeffreysGradP p q⟫)
    (continuous_const.mul (continuous_id.inner continuous_const))
  have hmap : (multivariateGaussian 0 (multinomialCovMatrix p)).map
      (fun z : EuclideanSpace ℝ (Fin r) ↦ (√V)⁻¹ * ⟪z, jeffreysGradP p q⟫) =
      (gaussianReal 0 1).map (id : ℝ → ℝ) := by
    have h1 : (fun z : EuclideanSpace ℝ (Fin r) ↦ (√V)⁻¹ * ⟪z, jeffreysGradP p q⟫) =
        (fun y : ℝ ↦ (√V)⁻¹ * y) ∘ (fun z : EuclideanSpace ℝ (Fin r) ↦ ⟪z, jeffreysGradP p q⟫) :=
      rfl
    have hm1 : Measurable (fun y : ℝ ↦ (√V)⁻¹ * y) := by fun_prop
    have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin r) ↦ ⟪z, jeffreysGradP p q⟫) := by fun_prop
    have hproj_law := map_inner_right_multivariateGaussian (0 : EuclideanSpace ℝ (Fin r))
      (jeffreysGradP p q) (posSemidef_multinomialCovMatrix p)
    let v : ℝ≥0 := ⟨V, hV.le⟩
    have hv : (⟨(jeffreysGradP p q).ofLp ⬝ᵥ
          (multinomialCovMatrix p).mulVec (jeffreysGradP p q).ofLp,
        (posSemidef_multinomialCovMatrix p).dotProduct_mulVec_nonneg _⟩ : ℝ≥0) = v :=
      NNReal.coe_injective rfl
    rw [inner_zero_left, hv] at hproj_law
    rw [h1, ← Measure.map_map hm1 hm2, hproj_law, gaussianReal_map_const_mul, mul_zero,
      Measure.map_id]
    congr 1; apply NNReal.coe_injective
    change ((√V)⁻¹ ^ 2) * (v : ℝ) = 1
    rw [inv_pow, Real.sq_sqrt hV.le]
    change (V⁻¹) * V = 1
    exact inv_mul_cancel₀ hV.ne'
  refine (tendstoInDistribution_congr_target aemeasurable_id hmap hcomp).congr
    (fun _ ↦ .of_forall fun x ↦ ?_) .rfl
  dsimp only [Function.comp_def, id_eq]
  rw [div_eq_inv_mul]

private lemma sqrt_div_add_mem_Icc (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x / (x + y)) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hy)

private lemma sqrt_mul_div_sqrt_eq_harmonic {a b V₁ V₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV₁ : 0 < V₁) (hV₂ : 0 ≤ V₂) :
    √(b * V₁ / (b * V₁ + a * V₂)) * (√a / √V₁) = √(a * b / (b * V₁ + a * V₂)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ √(b * V₁ / (b * V₁ + a * V₂)) * (√a / √V₁)),
        mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha, Real.sq_sqrt hV₁.le]
      congr 1
      field_simp [hV₁.ne']

private lemma harmonic_le_inv_sqrt_mul {a b V₁ V₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV₁ : 0 < V₁) (hV₂ : 0 ≤ V₂) :
    √(a * b / (b * V₁ + a * V₂)) ≤ (√V₁)⁻¹ * √a := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero]; positivity
  · have hfrac : a * b / (b * V₁ + a * V₂) ≤ a / V₁ := by
      rw [div_le_div_iff₀ (by positivity) hV₁]
      nlinarith [mul_nonneg ha hV₂]
    calc √(a * b / (b * V₁ + a * V₂)) ≤ √(a / V₁) := Real.sqrt_le_sqrt hfrac
      _ = (√V₁)⁻¹ * √a := by rw [Real.sqrt_div ha, div_eq_inv_mul]

private lemma sqrt_div_sqrt_div_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    √(a / c) / √(b / c) = √(a / b) := by
  rw [Real.sqrt_div ha, Real.sqrt_div hb.le,
    div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hc).ne', ← Real.sqrt_div ha]

/-- **Repaired two-sample asymptotic normality** (fixing the source asymptotic normality theorem
without any sample-ratio limit assumption): for distinct positive simplices `p ≠ q` on `Fin r` and
arbitrary sample sizes `n k, m k → ∞` along a countably generated filter `l`,
`√((n k * m k) / (m k * trueV1 p q + n k * trueV2 p q)) * (streamJeffreysDiv (n k) (m k) ω.1 ω.2
- jeffreysDivReal p q)` converges in distribution to `gaussianReal 0 1`. -/
theorem stream_jeffreysDiv_asymptotic_normality {r : ℕ} {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) {l : Filter ι} [l.IsCountablyGenerated]
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
          (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
      l (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
      (gaussianReal 0 1) := by
  let Pp := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let Pq := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  let V₁ : ℝ := trueV1 p q
  let V₂ : ℝ := trueV2 p q
  have hV₁ : 0 < V₁ := (trueV1_pos_iff hp hq).mpr hpq
  have hV₂ : 0 < V₂ := (trueV2_pos_iff hp hq).mpr hpq
  have hCLTp := (streamFreqVec_tendstoInDistribution p).comp_tendsto hn
  have hCLTq := (streamFreqVec_tendstoInDistribution q).comp_tendsto hm
  let gp := jeffreysGradP p q
  let gq := jeffreysGradP q p
  have hproj_p := streamFreqVec_proj_tendstoInDistribution hp hq hpq hn
  have hproj_q : TendstoInDistribution
      (fun k y ↦ ⟪√(m k : ℝ) • (streamFreqVec (m k) y - pVec q), gq⟫ / √V₂) l
      (id : ℝ → ℝ) (fun _ ↦ Pq) (gaussianReal 0 1) :=
    streamFreqVec_proj_tendstoInDistribution hq hp hpq.symm hm
  let a : ι → ℝ := fun k ↦ √((m k : ℝ) * V₁ / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂))
  let b : ι → ℝ := fun k ↦ √((n k : ℝ) * V₂ / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂))
  have ha_mem (k : ι) : a k ∈ Icc (0 : ℝ) 1 :=
    sqrt_div_add_mem_Icc ((m k : ℝ) * V₁) ((n k : ℝ) * V₂) (by positivity) (by positivity)
  have hb_mem (k : ι) : b k ∈ Icc (0 : ℝ) 1 := by
    simpa only [b, add_comm] using
      sqrt_div_add_mem_Icc ((n k : ℝ) * V₂) ((m k : ℝ) * V₁) (by positivity) (by positivity)
  have hsq : ∀ᶠ k in l, a k ^ 2 + b k ^ 2 = 1 := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
    have hd : 0 < (m k : ℝ) * V₁ + (n k : ℝ) * V₂ := by positivity
    dsimp [a, b]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hd.ne']
  have hlin := tendstoInDistribution_twoSample_linear_comb_gaussianReal_weights ha_mem hb_mem hsq
    hproj_p hproj_q
  let s : ι → ℝ := fun k ↦ √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂))
  let L : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ :=
    (innerSL ℝ gp).comp (ContinuousLinearMap.fst ℝ _ _) +
      (innerSL ℝ gq).comp (ContinuousLinearMap.snd ℝ _ _)
  have hlin_eq (k : ι) (ω : (ℕ → Fin r) × (ℕ → Fin r)) :
      a k * (⟪√(n k : ℝ) • (streamFreqVec (n k) ω.1 - pVec p), gp⟫ / √V₁) +
          b k * (⟪√(m k : ℝ) • (streamFreqVec (m k) ω.2 - pVec q), gq⟫ / √V₂) =
        s k * L (streamFreqVec (n k) ω.1 - pVec p, streamFreqVec (m k) ω.2 - pVec q) := by
    have hL : L (streamFreqVec (n k) ω.1 - pVec p, streamFreqVec (m k) ω.2 - pVec q) =
        ⟪streamFreqVec (n k) ω.1 - pVec p, gp⟫ + ⟪streamFreqVec (m k) ω.2 - pVec q, gq⟫ := by
      simp [L, real_inner_comm]
    rw [hL, real_inner_smul_left, real_inner_smul_left, mul_add]
    have ha_mul : a k * (√(n k : ℝ) / √V₁) = s k :=
      sqrt_mul_div_sqrt_eq_harmonic (Nat.cast_nonneg _) (Nat.cast_nonneg _) hV₁ hV₂.le
    have hb_mul : b k * (√(m k : ℝ) / √V₂) = s k := by
      simpa only [b, s, mul_comm (m k : ℝ) (n k : ℝ), add_comm] using
        sqrt_mul_div_sqrt_eq_harmonic (Nat.cast_nonneg (m k)) (Nat.cast_nonneg (n k)) hV₂ hV₁.le
    calc
      a k * (√(n k : ℝ) * ⟪streamFreqVec (n k) ω.1 - pVec p, gp⟫ / √V₁) +
          b k * (√(m k : ℝ) * ⟪streamFreqVec (m k) ω.2 - pVec q, gq⟫ / √V₂)
          = (a k * (√(n k : ℝ) / √V₁)) * ⟪streamFreqVec (n k) ω.1 - pVec p, gp⟫ +
              (b k * (√(m k : ℝ) / √V₂)) * ⟪streamFreqVec (m k) ω.2 - pVec q, gq⟫ := by ring
      _ = s k * ⟪streamFreqVec (n k) ω.1 - pVec p, gp⟫ +
            s k * ⟪streamFreqVec (m k) ω.2 - pVec q, gq⟫ := by rw [ha_mul, hb_mul]
  have hstat_aem (k : ι) : AEMeasurable
      (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        s k * (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q)) (Pp.prod Pq) :=
    (((measurable_streamJeffreysDiv (n k) (m k)).sub measurable_const).const_mul (s k)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin hstat_aem fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨R₁, hR₁1, hR₁_ev⟩ := exists_eventually_measureReal_norm_ge_lt_of_clt hCLTp hη4
  obtain ⟨R₂, hR₂1, hR₂_ev⟩ := exists_eventually_measureReal_norm_ge_lt_of_clt hCLTq hη4
  let R : ℝ := max R₁ R₂
  have hR_pos : 0 < R := zero_lt_one.trans_le (hR₁1.trans (le_max_left _ _))
  let vMin : ℝ := min (√V₁) (√V₂)
  have hvMin_pos : 0 < vMin := lt_min (Real.sqrt_pos.mpr hV₁) (Real.sqrt_pos.mpr hV₂)
  let c : ℝ := ε * vMin / (2 * R)
  have hc_pos : 0 < c := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp ((hasFDerivAt_jeffreysVec hp hq).isLittleO.bound hc_pos)
  filter_upwards [hR₁_ev, hR₂_ev,
    (streamFreqVec_tendsto_measureReal_norm_sub_ge p hn hδ_pos).eventually (gt_mem_nhds hη4),
    (streamFreqVec_tendsto_measureReal_norm_sub_ge q hm hδ_pos).eventually (gt_mem_nhds hη4)]
    with k hkR₁ hkR₂ hkδ₁ hkδ₂
  have hs_le_p : s k ≤ (√V₁)⁻¹ * √(n k : ℝ) :=
    harmonic_le_inv_sqrt_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) hV₁ hV₂.le
  have hs_le_q : s k ≤ (√V₂)⁻¹ * √(m k : ℝ) := by
    simpa only [s, mul_comm (m k : ℝ) (n k : ℝ), add_comm] using
      harmonic_le_inv_sqrt_mul (Nat.cast_nonneg (m k)) (Nat.cast_nonneg (n k)) hV₂ hV₁.le
  have hs_nn : 0 ≤ s k := Real.sqrt_nonneg _
  let E₁ : Set ((ℕ → Fin r) × (ℕ → Fin r)) :=
    {ω | R₁ ≤ ‖√(n k : ℝ) • (streamFreqVec (n k) ω.1 - pVec p)‖}
  let E₂ : Set ((ℕ → Fin r) × (ℕ → Fin r)) :=
    {ω | R₂ ≤ ‖√(m k : ℝ) • (streamFreqVec (m k) ω.2 - pVec q)‖}
  let E₃ : Set ((ℕ → Fin r) × (ℕ → Fin r)) := {ω | δ ≤ ‖streamFreqVec (n k) ω.1 - pVec p‖}
  let E₄ : Set ((ℕ → Fin r) × (ℕ → Fin r)) := {ω | δ ≤ ‖streamFreqVec (m k) ω.2 - pVec q‖}
  have hsub :
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ dist (s k * (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          (a k * (⟪√(n k : ℝ) • (streamFreqVec (n k) ω.1 - pVec p), gp⟫ / √V₁) +
            b k * (⟪√(m k : ℝ) • (streamFreqVec (m k) ω.2 - pVec q), gq⟫ / √V₂))} ⊆
      E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, E₁, E₂, E₃, E₄] at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hdist_lt : dist (streamFreqVec (n k) ω.1, streamFreqVec (m k) ω.2) (pVec p, pVec q) <
        δ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt h3 h4
    have hrem := hδ hdist_lt
    rw [jeffreysVec_streamFreqVec, jeffreysVec_pVec] at hrem
    change ‖streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q -
        L (streamFreqVec (n k) ω.1 - pVec p, streamFreqVec (m k) ω.2 - pVec q)‖ ≤
      c * ‖(streamFreqVec (n k) ω.1, streamFreqVec (m k) ω.2) - (pVec p, pVec q)‖ at hrem
    have hdiff_eq :
        s k * (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q) -
          (a k * (⟪√(n k : ℝ) • (streamFreqVec (n k) ω.1 - pVec p), gp⟫ / √V₁) +
            b k * (⟪√(m k : ℝ) • (streamFreqVec (m k) ω.2 - pVec q), gq⟫ / √V₂)) =
        s k * (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q -
          L (streamFreqVec (n k) ω.1 - pVec p, streamFreqVec (m k) ω.2 - pVec q)) := by
      rw [hlin_eq k ω]; ring
    have hnorm_p : s k * ‖streamFreqVec (n k) ω.1 - pVec p‖ < R / vMin := by
      calc s k * ‖streamFreqVec (n k) ω.1 - pVec p‖
            ≤ ((√V₁)⁻¹ * √(n k : ℝ)) * ‖streamFreqVec (n k) ω.1 - pVec p‖ :=
          mul_le_mul_of_nonneg_right hs_le_p (norm_nonneg _)
        _ = (√V₁)⁻¹ * ‖√(n k : ℝ) • (streamFreqVec (n k) ω.1 - pVec p)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        _ < (√V₁)⁻¹ * R₁ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (Real.sqrt_pos.mpr hV₁))
        _ ≤ vMin⁻¹ * R := mul_le_mul ((inv_le_inv₀ (Real.sqrt_pos.mpr hV₁) hvMin_pos).mpr
            (min_le_left _ _)) (le_max_left _ _) (by linarith [hR₁1]) (by positivity)
        _ = R / vMin := by rw [div_eq_mul_inv, mul_comm]
    have hnorm_q : s k * ‖streamFreqVec (m k) ω.2 - pVec q‖ < R / vMin := by
      calc s k * ‖streamFreqVec (m k) ω.2 - pVec q‖
            ≤ ((√V₂)⁻¹ * √(m k : ℝ)) * ‖streamFreqVec (m k) ω.2 - pVec q‖ :=
          mul_le_mul_of_nonneg_right hs_le_q (norm_nonneg _)
        _ = (√V₂)⁻¹ * ‖√(m k : ℝ) • (streamFreqVec (m k) ω.2 - pVec q)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        _ < (√V₂)⁻¹ * R₂ := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.sqrt_pos.mpr hV₂))
        _ ≤ vMin⁻¹ * R := mul_le_mul ((inv_le_inv₀ (Real.sqrt_pos.mpr hV₂) hvMin_pos).mpr
            (min_le_right _ _)) (le_max_right _ _) (by linarith [hR₂1]) (by positivity)
        _ = R / vMin := by rw [div_eq_mul_inv, mul_comm]
    have hprod_norm :
        ‖(streamFreqVec (n k) ω.1, streamFreqVec (m k) ω.2) - (pVec p, pVec q)‖ =
          max ‖streamFreqVec (n k) ω.1 - pVec p‖ ‖streamFreqVec (m k) ω.2 - pVec q‖ := rfl
    have hlt_ε :
        dist (s k * (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          (a k * (⟪√(n k : ℝ) • (streamFreqVec (n k) ω.1 - pVec p), gp⟫ / √V₁) +
            b k * (⟪√(m k : ℝ) • (streamFreqVec (m k) ω.2 - pVec q), gq⟫ / √V₂)) < ε := by
      rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg hs_nn]
      have hrem' :
          |streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q -
              L (streamFreqVec (n k) ω.1 - pVec p, streamFreqVec (m k) ω.2 - pVec q)| ≤
            c * max ‖streamFreqVec (n k) ω.1 - pVec p‖ ‖streamFreqVec (m k) ω.2 - pVec q‖ := by
        simpa only [Real.norm_eq_abs, hprod_norm] using hrem
      calc s k * |streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q -
            L (streamFreqVec (n k) ω.1 - pVec p, streamFreqVec (m k) ω.2 - pVec q)|
            ≤ s k * (c * max ‖streamFreqVec (n k) ω.1 - pVec p‖
                ‖streamFreqVec (m k) ω.2 - pVec q‖) := mul_le_mul_of_nonneg_left hrem' hs_nn
        _ = c * max (s k * ‖streamFreqVec (n k) ω.1 - pVec p‖)
              (s k * ‖streamFreqVec (m k) ω.2 - pVec q‖) := by
          rw [mul_left_comm, mul_max_of_nonneg _ _ hs_nn]
        _ < c * (R / vMin) := mul_lt_mul_of_pos_left (max_lt hnorm_p hnorm_q) hc_pos
        _ = ε / 2 := by dsimp [c]; field_simp [hvMin_pos.ne', hR_pos.ne']
        _ < ε := half_lt_self hε
    exact not_le_of_gt hlt_ε hω
  have hmE₁ : (Pp.prod Pq).real E₁ < η / 4 := by
    rwa [show E₁ = {ω | ω.1 ∈ {x | R₁ ≤ ‖√(n k : ℝ) • (streamFreqVec (n k) x - pVec p)‖}} from
        rfl, measureReal_prod_fst Pp Pq]
  have hmE₂ : (Pp.prod Pq).real E₂ < η / 4 := by
    rwa [show E₂ = {ω | ω.2 ∈ {y | R₂ ≤ ‖√(m k : ℝ) • (streamFreqVec (m k) y - pVec q)‖}} from
        rfl, measureReal_prod_snd Pp Pq]
  have hmE₃ : (Pp.prod Pq).real E₃ < η / 4 := by
    rwa [show E₃ = {ω | ω.1 ∈ {x | δ ≤ ‖streamFreqVec (n k) x - pVec p‖}} from rfl,
      measureReal_prod_fst Pp Pq]
  have hmE₄ : (Pp.prod Pq).real E₄ < η / 4 := by
    rwa [show E₄ = {ω | ω.2 ∈ {y | δ ≤ ‖streamFreqVec (m k) y - pVec q‖}} from rfl,
      measureReal_prod_snd Pp Pq]
  have hu1 := measureReal_mono (μ := Pp.prod Pq) hsub
  have hu2 := measureReal_union_le (μ := Pp.prod Pq) E₁ (E₂ ∪ (E₃ ∪ E₄))
  have hu3 := measureReal_union_le (μ := Pp.prod Pq) E₂ (E₃ ∪ E₄)
  have hu4 := measureReal_union_le (μ := Pp.prod Pq) E₃ E₄
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Product-filter specialization of `stream_jeffreysDiv_asymptotic_normality` as
`(n, m) → (+∞, +∞)`. -/
theorem stream_jeffreysDiv_asymptotic_normality_prod {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) :
    TendstoInDistribution
      (fun (nm : ℕ × ℕ) (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √(((nm.1 : ℝ) * (nm.2 : ℝ)) / ((nm.2 : ℝ) * trueV1 p q + (nm.1 : ℝ) * trueV2 p q)) *
          (streamJeffreysDiv nm.1 nm.2 ω.1 ω.2 - jeffreysDivReal p q))
      (atTop ×ˢ atTop) (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
      (gaussianReal 0 1) :=
  stream_jeffreysDiv_asymptotic_normality hp hq hpq tendsto_fst tendsto_snd

/-- **Studentized repaired two-sample asymptotic normality** (with plug-in empirical estimators
`trueV1 (streamSimplexOrSingle ...) (streamSimplexOrSingle ...)` and `trueV2 ...`), holding
without any convergence assumption on `n / (n + m)`. -/
theorem stream_jeffreysDiv_studentized_asymptotic_normality {r : ℕ} [NeZero r] {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) {l : Filter ι} [l.IsCountablyGenerated]
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √(((n k : ℝ) * (m k : ℝ)) /
          ((m k : ℝ) * trueV1 (streamSimplexOrSingle (n k) ω.1)
              (streamSimplexOrSingle (m k) ω.2) +
            (n k : ℝ) * trueV2 (streamSimplexOrSingle (n k) ω.1)
              (streamSimplexOrSingle (m k) ω.2))) *
          (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
      l (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
      (gaussianReal 0 1) := by
  let Pp := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let Pq := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  let V₁ : ℝ := trueV1 p q
  let V₂ : ℝ := trueV2 p q
  have hV₁ : 0 < V₁ := (trueV1_pos_iff hp hq).mpr hpq
  have hV₂ : 0 < V₂ := (trueV2_pos_iff hp hq).mpr hpq
  have hfixed := stream_jeffreysDiv_asymptotic_normality hp hq hpq hn hm
  let V₁_hat : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    trueV1 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2)
  let V₂_hat : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    trueV2 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2)
  let s : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    √(((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂))
  have hs_meas (k : ι) : Measurable (s k) := by
    have hp_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (n k) ω.1) :=
      (measurable_streamSimplexOrSingle (n k)).comp measurable_fst
    have hq_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (m k) ω.2) :=
      (measurable_streamSimplexOrSingle (m k)).comp measurable_snd
    exact Real.continuous_sqrt.measurable.comp
      ((((measurable_trueV1 hp_m hq_m).const_mul (m k : ℝ)).add
        ((measurable_trueV2 hp_m hq_m).const_mul (n k : ℝ))).div_const _)
  have hs_conv (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (Pp.prod Pq).real {ω | ε ≤ |s k ω - 1|}) l (𝓝 0) := by
    have hv1_conv := trueV1_streamSimplexOrSingle_tendsto_measureReal hp hq hn hm
      (by positivity : 0 < ε * V₁ / 2)
    have hv2_conv := trueV2_streamSimplexOrSingle_tendsto_measureReal hp hq hn hm
      (by positivity : 0 < ε * V₂ / 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using hv1_conv.add hv2_conv)
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
    have hden_pos : 0 < (m k : ℝ) * V₁ + (n k : ℝ) * V₂ := by positivity
    have hsub : {ω | ε ≤ |s k ω - 1|} ⊆
        {ω | ε * V₁ / 2 ≤ |V₁_hat k ω - V₁|} ∪ {ω | ε * V₂ / 2 ≤ |V₂_hat k ω - V₂|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hV₁_nn : 0 ≤ V₁_hat k ω := trueV1_nonneg _ _
      have hV₂_nn : 0 ≤ V₂_hat k ω := trueV2_nonneg _ _
      have hu_nn : 0 ≤ ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) /
          ((m k : ℝ) * V₁ + (n k : ℝ) * V₂) := by positivity
      have hs_sq : s k ω ^ 2 = ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) /
          ((m k : ℝ) * V₁ + (n k : ℝ) * V₂) := Real.sq_sqrt hu_nn
      have hsqrt_le : |s k ω - 1| ≤ |s k ω ^ 2 - 1| := by
        have hs_nn : 0 ≤ s k ω := Real.sqrt_nonneg _
        have hfac : |s k ω ^ 2 - 1| = |s k ω - 1| * (s k ω + 1) := by
          rw [show s k ω ^ 2 - 1 = (s k ω - 1) * (s k ω + 1) by ring, abs_mul,
            abs_of_nonneg (show 0 ≤ s k ω + 1 by linarith)]
        rw [hfac]
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      have hm_le : (m k : ℝ) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂) ≤ V₁⁻¹ := by
        rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ hV₁]
        nlinarith [mul_nonneg (Nat.cast_nonneg (n k)) hV₂.le]
      have hn_le : (n k : ℝ) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂) ≤ V₂⁻¹ := by
        rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ hV₂]
        nlinarith [mul_nonneg (Nat.cast_nonneg (m k)) hV₁.le]
      have hsq_id : s k ω ^ 2 - 1 =
          ((m k : ℝ) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂)) * (V₁_hat k ω - V₁) +
            ((n k : ℝ) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂)) * (V₂_hat k ω - V₂) := by
        rw [hs_sq]; field_simp [hden_pos.ne']; ring
      have hbound : |s k ω - 1| < ε := by
        calc |s k ω - 1| ≤ |s k ω ^ 2 - 1| := hsqrt_le
          _ ≤ ((m k : ℝ) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂)) * |V₁_hat k ω - V₁| +
                ((n k : ℝ) / ((m k : ℝ) * V₁ + (n k : ℝ) * V₂)) * |V₂_hat k ω - V₂| := by
            rw [hsq_id]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by positivity)]
            · rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ V₁⁻¹ * |V₁_hat k ω - V₁| + V₂⁻¹ * |V₂_hat k ω - V₂| :=
            add_le_add (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hn_le (abs_nonneg _))
          _ < V₁⁻¹ * (ε * V₁ / 2) + V₂⁻¹ * (ε * V₂ / 2) :=
            add_lt_add (mul_lt_mul_of_pos_left hnot.1 (inv_pos.mpr hV₁))
              (mul_lt_mul_of_pos_left hnot.2 (inv_pos.mpr hV₂))
          _ = ε := by field_simp [hV₁.ne', hV₂.ne']; ring
      exact not_le_of_gt hbound hω
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hdiv := hfixed.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero
    (fun k ↦ (hs_meas k).aemeasurable) hs_conv
  have hstat_meas (k : ι) : AEMeasurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
      √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω)) *
        (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q)) (Pp.prod Pq) := by
    have hp_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (n k) ω.1) :=
      (measurable_streamSimplexOrSingle (n k)).comp measurable_fst
    have hq_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (m k) ω.2) :=
      (measurable_streamSimplexOrSingle (m k)).comp measurable_snd
    have hden_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        (m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) :=
      ((measurable_trueV1 hp_m hq_m).const_mul (m k : ℝ)).add
        ((measurable_trueV2 hp_m hq_m).const_mul (n k : ℝ))
    exact ((Real.continuous_sqrt.measurable.comp (measurable_const.div hden_m)).mul
      ((measurable_streamJeffreysDiv (n k) (m k)).sub measurable_const)).aemeasurable
  refine hdiv.congr' hstat_meas ?_ (.of_forall fun _ ↦ div_one _)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
  filter_upwards with ω
  have hden_pos : 0 < (m k : ℝ) * V₁ + (n k : ℝ) * V₂ := by positivity
  have hhat_nn : 0 ≤ (m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (trueV1_nonneg _ _))
      (mul_nonneg (Nat.cast_nonneg _) (trueV2_nonneg _ _))
  rw [mul_div_right_comm]
  congr 1
  rcases eq_or_lt_of_le hhat_nn with h0 | hpos
  · dsimp only [s]
    rw [← h0, zero_div, Real.sqrt_zero, div_zero, div_zero, Real.sqrt_zero]
  · exact sqrt_div_sqrt_div_eq (by positivity) hpos hden_pos

/-- Product-filter specialization of `stream_jeffreysDiv_studentized_asymptotic_normality` as
`(n, m) → (+∞, +∞)`. -/
theorem stream_jeffreysDiv_studentized_asymptotic_normality_prod {r : ℕ} [NeZero r]
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) :
    TendstoInDistribution
      (fun (nm : ℕ × ℕ) (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √(((nm.1 : ℝ) * (nm.2 : ℝ)) /
          ((nm.2 : ℝ) * trueV1 (streamSimplexOrSingle nm.1 ω.1)
              (streamSimplexOrSingle nm.2 ω.2) +
            (nm.1 : ℝ) * trueV2 (streamSimplexOrSingle nm.1 ω.1)
              (streamSimplexOrSingle nm.2 ω.2))) *
          (streamJeffreysDiv nm.1 nm.2 ω.1 ω.2 - jeffreysDivReal p q))
      (atTop ×ˢ atTop) (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
      (gaussianReal 0 1) :=
  stream_jeffreysDiv_studentized_asymptotic_normality hp hq hpq tendsto_fst tendsto_snd

end RepairedAsymptoticNormality

/-! ### Source discrepancy proofs and concrete counterexamples -/

section SourceErrataDisproofs

/-- For `2 ≤ a` and `2 ≤ b`, the harmonic quantity `(a * b) / (a + b)` is at least `1`. -/
theorem harmonic_ge_one_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    1 ≤ ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ)) := by
  have ha' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [one_le_div (by linarith)]
  nlinarith

/-- Whenever `n k → +∞` and `m k → +∞`, the harmonic quantity `(n k * m k) / (n k + m k)` tends
to `+∞`. -/
theorem tendsto_harmonic_atTop {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) :
    Tendsto (fun k ↦ ((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) l atTop := by
  have hn' : Tendsto (fun k ↦ (n k : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hm' : Tendsto (fun k ↦ (m k : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  have hmin_top : Tendsto (fun k ↦ min (n k : ℝ) (m k : ℝ)) l atTop :=
    tendsto_atTop.mpr fun b ↦
      ((hn'.eventually (eventually_ge_atTop b)).and (hm'.eventually (eventually_ge_atTop b))).mono
        fun _ hk ↦ le_min hk.1 hk.2
  refine tendsto_atTop_mono (fun k ↦ ?_) (hmin_top.atTop_div_const zero_lt_two)
  rcases Nat.eq_zero_or_pos (n k + m k) with h0 | hpos
  · have hn0 : n k = 0 := by omega
    simp [hn0]
  · have hsum_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) := by exact_mod_cast hpos
    rw [div_le_div_iff₀ zero_lt_two hsum_pos]
    rcases le_total (n k : ℝ) (m k : ℝ) with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith

/-- Disproof of the source paper's sample-size condition (`sample.tex` lines 184 and 449):
there do not exist sequences `n, m : ℕ → ℕ` with `n → ∞`, `m → ∞`, and `γ ∈ (0, 1)` such that
`(n k * m k) / (n k + m k) → γ`. -/
theorem no_sequences_tendsto_harmonic_mem_Ioo :
    ¬ ∃ (n m : ℕ → ℕ) (γ : ℝ),
      Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧ γ ∈ Ioo (0 : ℝ) 1 ∧
        Tendsto (fun k ↦ ((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 γ) := by
  rintro ⟨n, m, γ, hn, hm, -, hlim⟩
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_harmonic_atTop hn hm) γ hlim

private lemma gaussianReal_zero_var_inj {v₁ v₂ : ℝ≥0}
    (h : gaussianReal 0 v₁ = gaussianReal 0 v₂) : v₁ = v₂ := by
  have hcf := congrArg (fun μ : Measure ℝ ↦ (charFun μ 1).re) h
  have hval (v : ℝ≥0) : (charFun (gaussianReal 0 v) 1).re = Real.exp (-((v : ℝ) / 2)) := by
    rw [charFun_gaussianReal]
    have harg : ((1 : ℝ) : ℂ) * (0 : ℝ) * Complex.I - (v : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2 =
        ((-((v : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_ofReal_re]
  rw [hval v₁, hval v₂] at hcf
  have hv : (v₁ : ℝ) = (v₂ : ℝ) := by linarith [Real.exp_injective hcf]
  exact NNReal.coe_injective hv

private lemma not_tendstoInDistribution_gaussianReal_of_ne {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} [l.NeBot] {X : (i : ι) → Ω i → ℝ}
    {v₁ v₂ : ℝ≥0} (hne : v₁ ≠ v₂)
    (h1 : TendstoInDistribution X l (id : ℝ → ℝ) P (gaussianReal 0 v₁)) :
    ¬ TendstoInDistribution X l (id : ℝ → ℝ) P (gaussianReal 0 v₂) := by
  intro h2
  have hpm := tendsto_nhds_unique h1.tendsto h2.tendsto
  have hmeas : gaussianReal 0 v₁ = gaussianReal 0 v₂ := by
    have h' := congrArg ProbabilityMeasure.toMeasure hpm
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using h'
  exact hne (gaussianReal_zero_var_inj hmeas)

private lemma mem_Icc_of_tendsto_ratio {ι : Type*} {l : Filter ι} [l.NeBot] {n m : ι → ℕ}
    {γ : ℝ} (hγ : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) l (𝓝 γ)) :
    γ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ge_of_tendsto hγ (Eventually.of_forall fun k ↦ by positivity),
    le_of_tendsto hγ (Eventually.of_forall fun k ↦ ?_)⟩
  rcases Nat.eq_zero_or_pos (n k + m k) with h0 | hpos
  · have hn0 : n k = 0 := by omega
    simp [hn0]
  · exact (div_le_one (by exact_mod_cast hpos)).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))

private lemma weighted_paper_bounds {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) (hpq : p ≠ q) {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) :
    0 < (1 - γ) * paperV1 p q + γ * paperV2 p q ∧
      (1 - γ) * paperV1 p q + γ * paperV2 p q < (1 - γ) * trueV1 p q + γ * trueV2 p q := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have hpv1 : 0 < paperV1 p q := (paperV1_pos_iff hp hq).mpr hpq
  have hpv2 : 0 < paperV2 p q := (paperV2_pos_iff hp hq).mpr hpq
  have hlt1 : 0 < trueV1 p q - paperV1 p q := sub_pos.mpr (paperV1_lt_trueV1_of_ne hp hq hpq)
  have hlt2 : 0 < trueV2 p q - paperV2 p q := sub_pos.mpr (paperV2_lt_trueV2_of_ne hp hq hpq)
  let m₁ := min (paperV1 p q) (paperV2 p q)
  let m₂ := min (trueV1 p q - paperV1 p q) (trueV2 p q - paperV2 p q)
  have hm₁ : 0 < m₁ := lt_min hpv1 hpv2
  have hm₂ : 0 < m₂ := lt_min hlt1 hlt2
  refine ⟨?_, ?_⟩
  · have hge : m₁ ≤ (1 - γ) * paperV1 p q + γ * paperV2 p q := by
      calc m₁ = (1 - γ) * m₁ + γ * m₁ := by ring
        _ ≤ (1 - γ) * paperV1 p q + γ * paperV2 p q :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1γ)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hγ.1)
    linarith
  · have hge : m₂ ≤ ((1 - γ) * trueV1 p q + γ * trueV2 p q) -
        ((1 - γ) * paperV1 p q + γ * paperV2 p q) := by
      calc m₂ = (1 - γ) * m₂ + γ * m₂ := by ring
        _ ≤ (1 - γ) * (trueV1 p q - paperV1 p q) + γ * (trueV2 p q - paperV2 p q) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1γ)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hγ.1)
        _ = _ := by ring
    linarith

private lemma tendsto_weighted_paper_quot {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {γ : ℝ}
    (hγ : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) l (𝓝 γ))
    {a₁ a₂ b₁ b₂ : ℝ} (hb_pos : 0 < (1 - γ) * b₁ + γ * b₂) :
    Tendsto (fun k ↦ ((m k : ℝ) * a₁ + (n k : ℝ) * a₂) / ((m k : ℝ) * b₁ + (n k : ℝ) * b₂))
      l (𝓝 (((1 - γ) * a₁ + γ * a₂) / ((1 - γ) * b₁ + γ * b₂))) := by
  have hratio_m : Tendsto (fun k ↦ (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) l (𝓝 (1 - γ)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hγ).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
    have hsum_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) := by positivity
    field_simp [hsum_pos.ne']; ring
  have hnum := (hratio_m.mul_const a₁).add (hγ.mul_const a₂)
  have hden := (hratio_m.mul_const b₁).add (hγ.mul_const b₂)
  refine (hnum.div hden hb_pos.ne').congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
  have hsum_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) := by positivity
  simp only [Pi.div_apply]
  field_simp [hsum_pos.ne']

private lemma tendstoInDistribution_div_sqrt_quot {r : ℕ} {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) {l : Filter ι} [l.IsCountablyGenerated]
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {s : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ}
    (hs_meas : ∀ k, AEMeasurable (s k)
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)))
    {den num : ℝ} (hden : 0 < den) (hnum : 0 < num)
    (hs_prob : ∀ ε > 0, Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω | ε ≤ |s k ω - √(den / num)|}) l (𝓝 0))
    {v : ℝ≥0} (hv : (v : ℝ) = num / den) :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        (√(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
          (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q)) / s k ω)
      l (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
      (gaussianReal 0 v) := by
  let c : ℝ := √(den / num)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hden hnum)
  have hdiv :=
    (stream_jeffreysDiv_asymptotic_normality hp hq hpq hn hm).div_of_tendsto_measure_abs_sub_ge
      hc_pos.ne' hs_meas hs_prob
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ x / c) = (gaussianReal 0 v).map (id : ℝ → ℝ) := by
    have hfun : (fun x : ℝ ↦ x / c) = fun x : ℝ ↦ c⁻¹ * x := by ext x; rw [div_eq_inv_mul]
    rw [hfun, gaussianReal_map_const_mul, mul_zero, Measure.map_id]
    congr 1; apply NNReal.coe_injective
    simp only [NNReal.coe_mk, mul_one, inv_pow]
    rw [Real.sq_sqrt (div_nonneg hden.le hnum.le), inv_div, hv]
  exact tendstoInDistribution_congr_target aemeasurable_id hmap hdiv

/-- **Asymptotic non-unit variance under `paperV1` and `paperV2` (fixed-parameter version)**:
for distinct positive simplices `p ≠ q`, whenever `n k / (n k + m k) → γ` along a nontrivial
countably generated filter `l` with `n k, m k → ∞`, the paper's normalization using `paperV1 p q`
and `paperV2 p q` converges in distribution to `gaussianReal 0 v` with `v > 1` (and does not
converge to `gaussianReal 0 1`). -/
theorem paper_variance_clt_ratio_form {r : ℕ} {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {γ : ℝ}
    (hγ : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) l (𝓝 γ)) :
    0 < (1 - γ) * paperV1 p q + γ * paperV2 p q ∧
      ∃ v : ℝ≥0,
        (v : ℝ) = ((1 - γ) * trueV1 p q + γ * trueV2 p q) /
          ((1 - γ) * paperV1 p q + γ * paperV2 p q) ∧
        1 < (v : ℝ) ∧
        TendstoInDistribution
          (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q)) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          l (id : ℝ → ℝ)
          (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
            (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
          (gaussianReal 0 v) ∧
        ¬ TendstoInDistribution
          (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q)) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          l (id : ℝ → ℝ)
          (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
            (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
          (gaussianReal 0 1) := by
  let Pp := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let Pq := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  obtain ⟨hden_pos, hden_lt_num⟩ :=
    weighted_paper_bounds hp hq hpq (mem_Icc_of_tendsto_ratio hγ)
  let den : ℝ := (1 - γ) * paperV1 p q + γ * paperV2 p q
  let num : ℝ := (1 - γ) * trueV1 p q + γ * trueV2 p q
  have hnum_pos : 0 < num := hden_pos.trans hden_lt_num
  let v : ℝ≥0 := ⟨num / den, div_nonneg hnum_pos.le hden_pos.le⟩
  have hv_gt : 1 < (v : ℝ) := (one_lt_div hden_pos).mpr hden_lt_num
  let s : ι → ℝ := fun k ↦
    √(((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q) /
      ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q))
  have hs_lim : Tendsto s l (𝓝 √(den / num)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_weighted_paper_quot hn hm hγ hnum_pos)
  have hs_prob (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (Pp.prod Pq).real {ω : (ℕ → Fin r) × (ℕ → Fin r) | ε ≤ |s k - √(den / num)|})
        l (𝓝 0) := by
    simpa only [Real.dist_eq] using tendsto_measureReal_dist_const_ge (fun _ ↦ Pp.prod Pq) hs_lim hε
  have hdiv_v := tendstoInDistribution_div_sqrt_quot hp hq hpq hn hm
    (fun _ ↦ aemeasurable_const) hden_pos hnum_pos hs_prob (v := v) rfl
  have hpap_aem (k : ι) : AEMeasurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
      √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q)) *
        (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q)) (Pp.prod Pq) :=
    (((measurable_streamJeffreysDiv (n k) (m k)).sub measurable_const).const_mul _).aemeasurable
  have hpap : TendstoInDistribution (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
      √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q)) *
        (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
      l (id : ℝ → ℝ) (fun _ ↦ Pp.prod Pq) (gaussianReal 0 v) := by
    refine hdiv_v.congr' hpap_aem ?_ .rfl
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
    filter_upwards with ω
    have hd_t : 0 < (m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q := by
      have ht1 : 0 < trueV1 p q := (trueV1_pos_iff hp hq).mpr hpq
      have ht2 : 0 < trueV2 p q := (trueV2_pos_iff hp hq).mpr hpq
      positivity
    have hd_p : 0 < (m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q := by
      have hp1 : 0 < paperV1 p q := (paperV1_pos_iff hp hq).mpr hpq
      have hp2 : 0 < paperV2 p q := (paperV2_pos_iff hp hq).mpr hpq
      positivity
    rw [mul_div_right_comm]
    congr 1
    exact sqrt_div_sqrt_div_eq (by positivity) hd_p hd_t
  have hv_ne : v ≠ 1 := fun h ↦ hv_gt.ne' (congrArg NNReal.toReal h)
  exact ⟨hden_pos, v, rfl, hv_gt, hpap, not_tendstoInDistribution_gaussianReal_of_ne hv_ne hpap⟩

/-- **Asymptotic non-unit variance under studentized plug-in `paperV1` and `paperV2`**:
under the hypotheses of `paper_variance_clt_ratio_form`, replacing `paperV1 p q` and `paperV2 p q`
by their plug-in empirical estimators `paperV1 (streamSimplexOrSingle ...)` and
`paperV2 (streamSimplexOrSingle ...)` yields convergence in distribution to `gaussianReal 0 v`
with `v > 1`, and fails to converge to `gaussianReal 0 1`. -/
theorem paperV1_studentized_limit_ne_gaussian_zero_one {r : ℕ} [NeZero r] {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {γ : ℝ}
    (hγ : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) l (𝓝 γ)) :
    0 < (1 - γ) * paperV1 p q + γ * paperV2 p q ∧
      ∃ v : ℝ≥0,
        (v : ℝ) = ((1 - γ) * trueV1 p q + γ * trueV2 p q) /
          ((1 - γ) * paperV1 p q + γ * paperV2 p q) ∧
        1 < (v : ℝ) ∧
        TendstoInDistribution
          (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2) +
                (n k : ℝ) * paperV2 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2))) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          l (id : ℝ → ℝ)
          (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
            (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
          (gaussianReal 0 v) ∧
        ¬ TendstoInDistribution
          (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2) +
                (n k : ℝ) * paperV2 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2))) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          l (id : ℝ → ℝ)
          (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
            (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
          (gaussianReal 0 1) := by
  let Pp := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let Pq := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  obtain ⟨hden_pos, hden_lt_num⟩ :=
    weighted_paper_bounds hp hq hpq (mem_Icc_of_tendsto_ratio hγ)
  let den : ℝ := (1 - γ) * paperV1 p q + γ * paperV2 p q
  let num : ℝ := (1 - γ) * trueV1 p q + γ * trueV2 p q
  have hnum_pos : 0 < num := hden_pos.trans hden_lt_num
  let v : ℝ≥0 := ⟨num / den, div_nonneg hnum_pos.le hden_pos.le⟩
  have hv_gt : 1 < (v : ℝ) := (one_lt_div hden_pos).mpr hden_lt_num
  let c : ℝ := √(den / num)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hden_pos hnum_pos)
  let V₁_hat : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    paperV1 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2)
  let V₂_hat : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    paperV2 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2)
  let s_hat : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    √(((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) /
      ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q))
  have hs_meas (k : ι) : Measurable (s_hat k) := by
    have hp_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (n k) ω.1) :=
      (measurable_streamSimplexOrSingle (n k)).comp measurable_fst
    have hq_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (m k) ω.2) :=
      (measurable_streamSimplexOrSingle (m k)).comp measurable_snd
    exact Real.continuous_sqrt.measurable.comp
      ((((measurable_paperV1 hp_m hq_m).const_mul (m k : ℝ)).add
        ((measurable_paperV2 hp_m hq_m).const_mul (n k : ℝ))).div_const _)
  have hs_hat_prob (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (Pp.prod Pq).real {ω | ε ≤ |s_hat k ω - c|}) l (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (Real.continuous_sqrt.continuousAt (x := den / num)) ε hε
    have ht1 : 0 < trueV1 p q := (trueV1_pos_iff hp hq).mpr hpq
    have ht2 : 0 < trueV2 p q := (trueV2_pos_iff hp hq).mpr hpq
    let tmin : ℝ := min (trueV1 p q) (trueV2 p q)
    have htmin_pos : 0 < tmin := lt_min ht1 ht2
    have hv1_conv := paperV1_streamSimplexOrSingle_tendsto_measureReal hp hq hn hm
      (by positivity : 0 < δ * tmin / 4)
    have hv2_conv := paperV2_streamSimplexOrSingle_tendsto_measureReal hp hq hn hm
      (by positivity : 0 < δ * tmin / 4)
    have hdet_quot := tendsto_weighted_paper_quot hn hm hγ hnum_pos
      (a₁ := paperV1 p q) (a₂ := paperV2 p q) (b₁ := trueV1 p q) (b₂ := trueV2 p q)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using hv1_conv.add hv2_conv)
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0),
      hdet_quot.eventually (Metric.ball_mem_nhds (den / num) (half_pos hδ_pos))] with
      k hnk hmk hkdet
    have hden_k_pos : 0 < (m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q := by positivity
    have hsub : {ω | ε ≤ |s_hat k ω - c|} ⊆
        {ω | δ * tmin / 4 ≤ |V₁_hat k ω - paperV1 p q|} ∪
          {ω | δ * tmin / 4 ≤ |V₂_hat k ω - paperV2 p q|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      let q_hat : ℝ := ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) /
        ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)
      let q_det : ℝ := ((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q) /
        ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)
      have hm_le : (m k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q) ≤ tmin⁻¹ := by
        rw [div_le_iff₀ hden_k_pos, inv_mul_eq_div, le_div_iff₀ htmin_pos]
        have h1 : tmin ≤ trueV1 p q := min_le_left _ _
        nlinarith [mul_nonneg (Nat.cast_nonneg (n k)) ht2.le]
      have hn_le : (n k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q) ≤ tmin⁻¹ := by
        rw [div_le_iff₀ hden_k_pos, inv_mul_eq_div, le_div_iff₀ htmin_pos]
        have h2 : tmin ≤ trueV2 p q := min_le_right _ _
        nlinarith [mul_nonneg (Nat.cast_nonneg (m k)) ht1.le]
      have hq_diff : |q_hat - q_det| < δ / 2 := by
        have heq : q_hat - q_det =
            ((m k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
              (V₁_hat k ω - paperV1 p q) +
            ((n k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
              (V₂_hat k ω - paperV2 p q) := by
          dsimp [q_hat, q_det]; field_simp [hden_k_pos.ne']; ring
        have habs_le : |q_hat - q_det| ≤
            ((m k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
              |V₁_hat k ω - paperV1 p q| +
            ((n k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
              |V₂_hat k ω - paperV2 p q| := by
          rw [heq]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (by positivity)]
          · rw [abs_mul, abs_of_nonneg (by positivity)]
        calc |q_hat - q_det|
              ≤ ((m k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
                  |V₁_hat k ω - paperV1 p q| +
                ((n k : ℝ) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
                  |V₂_hat k ω - paperV2 p q| := habs_le
          _ ≤ tmin⁻¹ * |V₁_hat k ω - paperV1 p q| + tmin⁻¹ * |V₂_hat k ω - paperV2 p q| :=
            add_le_add (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hn_le (abs_nonneg _))
          _ < tmin⁻¹ * (δ * tmin / 4) + tmin⁻¹ * (δ * tmin / 4) :=
            add_lt_add (mul_lt_mul_of_pos_left hnot.1 (inv_pos.mpr htmin_pos))
              (mul_lt_mul_of_pos_left hnot.2 (inv_pos.mpr htmin_pos))
          _ = δ / 2 := by field_simp [htmin_pos.ne']; ring
      have hdist_q : dist q_hat (den / num) < δ := by
        rw [Real.dist_eq]
        have h2 := Metric.mem_ball.mp hkdet
        rw [Real.dist_eq] at h2
        linarith [abs_sub_le q_hat q_det (den / num)]
      have hlt := hδ hdist_q
      rw [Real.dist_eq] at hlt
      exact not_le_of_gt hlt hω
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hdiv_v := tendstoInDistribution_div_sqrt_quot hp hq hpq hn hm
    (fun k ↦ (hs_meas k).aemeasurable) hden_pos hnum_pos hs_hat_prob (v := v) rfl
  have hstat_meas (k : ι) : AEMeasurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
      √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω)) *
        (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q)) (Pp.prod Pq) := by
    have hp_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (n k) ω.1) :=
      (measurable_streamSimplexOrSingle (n k)).comp measurable_fst
    have hq_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamSimplexOrSingle (m k) ω.2) :=
      (measurable_streamSimplexOrSingle (m k)).comp measurable_snd
    have hden_m : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        (m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) :=
      ((measurable_paperV1 hp_m hq_m).const_mul (m k : ℝ)).add
        ((measurable_paperV2 hp_m hq_m).const_mul (n k : ℝ))
    exact ((Real.continuous_sqrt.measurable.comp (measurable_const.div hden_m)).mul
      ((measurable_streamJeffreysDiv (n k) (m k)).sub measurable_const)).aemeasurable
  have hpap_plug : TendstoInDistribution (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
      √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω)) *
        (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
      l (id : ℝ → ℝ) (fun _ ↦ Pp.prod Pq) (gaussianReal 0 v) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv_v hstat_meas fun ε hε ↦ ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hs_hat_prob (c / 2) (half_pos hc_pos))
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hs_pos : 0 < s_hat k ω := by linarith [(abs_lt.mp hlt).1]
    have hden_pos_k : 0 < (m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q := by
      have ht1 : 0 < trueV1 p q := (trueV1_pos_iff hp hq).mpr hpq
      have ht2 : 0 < trueV2 p q := (trueV2_pos_iff hp hq).mpr hpq
      positivity
    have hhat_pos : 0 < (m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω := by
      by_contra! hle
      have hq_le : ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) /
          ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hden_pos_k.le
      rw [show s_hat k ω = √(((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω) /
          ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) from rfl,
        Real.sqrt_eq_zero_of_nonpos hq_le] at hs_pos
      exact lt_irrefl 0 hs_pos
    have heq : √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω)) *
          (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q) =
        (√(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
          (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q)) / s_hat k ω := by
      have hsqrt : √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * V₁_hat k ω + (n k : ℝ) * V₂_hat k ω)) =
          √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) /
            s_hat k ω :=
        (sqrt_div_sqrt_div_eq (a := (n k : ℝ) * (m k : ℝ))
          (by positivity) hhat_pos hden_pos_k).symm
      rw [hsqrt, div_mul_eq_mul_div]
    rw [heq, dist_self] at hω
    exact not_le_of_gt hε hω
  have hv_ne : v ≠ 1 := fun h ↦ hv_gt.ne' (congrArg NNReal.toReal h)
  exact ⟨hden_pos, v, rfl, hv_gt, hpap_plug,
    not_tendstoInDistribution_gaussianReal_of_ne hv_ne hpap_plug⟩

private lemma binomTilt_quarter_ne_half :
    binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) ≠
      binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) := by
  intro heq
  have hw := congrArg (fun s : Convexity.StdSimplex ℝ≥0 (Fin 2) ↦ (s.weights 0 : ℝ)) heq
  have hwp : ((binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num)).weights 0 : ℝ) = 3 / 4 := by
    change ((binomTiltSimplex 2 _ _ _ _ _ _).weights 0 : ℝ) = 3 / 4
    rw [coe_weights_binomTiltSimplex, binomTiltWeight_def]; norm_num
  have hwq : ((binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)).weights 0 : ℝ) = 1 / 2 := by
    change ((binomTiltSimplex 2 _ _ _ _ _ _).weights 0 : ℝ) = 1 / 2
    rw [coe_weights_binomTiltSimplex, binomTiltWeight_def]; norm_num
  linarith

/-- Concrete two-bin counterexample using `binomTiltStdSimplex` (`θ₁ = 1/4`, `θ₀ = 1/2`, equal
sample sizes `n k = m k = k + 1`): `paperV1 p q ≠ trueV1 p q` (`0 < paperV1 p q < trueV1 p q`),
and both the fixed-parameter and plug-in paper-variance statistics converge to `gaussianReal 0 v`
with `v = (trueV1 p q + trueV2 p q) / (paperV1 p q + paperV2 p q) > 1` rather than
`gaussianReal 0 1`. -/
theorem paperV1_two_simplex_discrepancy :
    let p : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
      binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    let q : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
      binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    let n : ℕ → ℕ := fun k ↦ k + 1
    let m : ℕ → ℕ := fun k ↦ k + 1
    let P_prod := (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)
    IsPositiveSimplex p ∧ IsPositiveSimplex q ∧ p ≠ q ∧
      0 < paperV1 p q ∧ paperV1 p q < trueV1 p q ∧
      0 < paperV2 p q ∧ paperV2 p q < trueV2 p q ∧
      0 < paperV1 p q + paperV2 p q ∧
      ∃ v : ℝ≥0,
        (v : ℝ) = (trueV1 p q + trueV2 p q) / (paperV1 p q + paperV2 p q) ∧
        1 < (v : ℝ) ∧
        TendstoInDistribution
          (fun k (ω : (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q)) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          atTop (id : ℝ → ℝ) (fun _ ↦ P_prod) (gaussianReal 0 v) ∧
        ¬ TendstoInDistribution
          (fun k (ω : (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 p q + (n k : ℝ) * paperV2 p q)) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          atTop (id : ℝ → ℝ) (fun _ ↦ P_prod) (gaussianReal 0 1) ∧
        TendstoInDistribution
          (fun k (ω : (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2) +
                (n k : ℝ) * paperV2 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2))) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          atTop (id : ℝ → ℝ) (fun _ ↦ P_prod) (gaussianReal 0 v) ∧
        ¬ TendstoInDistribution
          (fun k (ω : (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            √(((n k : ℝ) * (m k : ℝ)) /
              ((m k : ℝ) * paperV1 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2) +
                (n k : ℝ) * paperV2 (streamSimplexOrSingle (n k) ω.1)
                  (streamSimplexOrSingle (m k) ω.2))) *
              (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
          atTop (id : ℝ → ℝ) (fun _ ↦ P_prod) (gaussianReal 0 1) := by
  let p : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  let q : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hp : IsPositiveSimplex p := isPositiveSimplex_binomTiltStdSimplex _ _ _
  have hq : IsPositiveSimplex q := isPositiveSimplex_binomTiltStdSimplex _ _ _
  have hpq : p ≠ q := binomTilt_quarter_ne_half
  have hn : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hγ : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    field_simp [hk.ne']; ring
  obtain ⟨_, v₁, hv₁_eq, hv₁_gt, hclt_fixed, hnot_fixed⟩ :=
    paper_variance_clt_ratio_form hp hq hpq hn hn hγ
  obtain ⟨_, v₂, hv₂_eq, _, hclt_plug, hnot_plug⟩ :=
    paperV1_studentized_limit_ne_gaussian_zero_one hp hq hpq hn hn hγ
  have hpv1 : 0 < paperV1 p q := (paperV1_pos_iff hp hq).mpr hpq
  have hpv2 : 0 < paperV2 p q := (paperV2_pos_iff hp hq).mpr hpq
  have hv_eq_ratio : (v₁ : ℝ) = (trueV1 p q + trueV2 p q) / (paperV1 p q + paperV2 p q) := by
    rw [hv₁_eq]
    have hden : 0 < paperV1 p q + paperV2 p q := add_pos hpv1 hpv2
    field_simp [hden.ne']; ring
  have hv12 : v₁ = v₂ := NNReal.coe_injective (hv₁_eq.trans hv₂_eq.symm)
  exact ⟨hp, hq, hpq, hpv1, paperV1_lt_trueV1_of_ne hp hq hpq, hpv2,
    paperV2_lt_trueV2_of_ne hp hq hpq, add_pos hpv1 hpv2, v₁, hv_eq_ratio, hv₁_gt,
    hclt_fixed, hnot_fixed, hv12 ▸ hclt_plug, hnot_plug⟩

end SourceErrataDisproofs

/-! ### Active non-vacuity witness on oscillating-ratio multinomial streams -/

section NonVacuityWitness

/-- Active non-vacuity witness instantiating both `stream_jeffreysDiv_asymptotic_normality` and
`stream_jeffreysDiv_studentized_asymptotic_normality` on concrete positive distinct two-bin
distributions from `binomTiltStdSimplex` with oscillating sample sizes whose ratio `n k / (n k +
m k)` does not converge. -/
theorem exists_stream_jeffreysDiv_asymptotic_normality_witness :
    ∃ (p q : Convexity.StdSimplex ℝ≥0 (Fin 2)) (n m : ℕ → ℕ),
      IsPositiveSimplex p ∧ IsPositiveSimplex q ∧ p ≠ q ∧
      0 < jeffreysDivReal p q ∧ 0 < trueV1 p q ∧ 0 < trueV2 p q ∧
      Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
      (¬ ∃ γ : ℝ, Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 γ)) ∧
      TendstoInDistribution
        (fun k (ω : (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
          √(((n k : ℝ) * (m k : ℝ)) / ((m k : ℝ) * trueV1 p q + (n k : ℝ) * trueV2 p q)) *
            (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
        atTop (id : ℝ → ℝ)
        (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
          (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun k (ω : (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
          √(((n k : ℝ) * (m k : ℝ)) /
            ((m k : ℝ) * trueV1 (streamSimplexOrSingle (n k) ω.1)
                (streamSimplexOrSingle (m k) ω.2) +
              (n k : ℝ) * trueV2 (streamSimplexOrSingle (n k) ω.1)
                (streamSimplexOrSingle (m k) ω.2))) *
            (streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q))
        atTop (id : ℝ → ℝ)
        (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
          (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q))
        (gaussianReal 0 1) := by
  let p : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  let q : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let n : ℕ → ℕ := fun k ↦ if Even k then k + 1 else 2 * (k + 1)
  let m : ℕ → ℕ := fun k ↦ if Even k then 2 * (k + 1) else k + 1
  have hp : IsPositiveSimplex p := isPositiveSimplex_binomTiltStdSimplex _ _ _
  have hq : IsPositiveSimplex q := isPositiveSimplex_binomTiltStdSimplex _ _ _
  have hpq : p ≠ q := binomTilt_quarter_ne_half
  have hj : 0 < jeffreysDivReal p q :=
    lt_of_le_of_ne (jeffreysDivReal_nonneg hp hq)
      (Ne.symm ((jeffreysDivReal_eq_zero_iff hp hq).not.mpr hpq))
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by dsimp [n]; split_ifs <;> omega⟩
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by dsimp [m]; split_ifs <;> omega⟩
  have hno_ratio :
      ¬ ∃ γ : ℝ, Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 γ) := by
    rintro ⟨γ, hγ⟩
    have heven_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hodd_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have heven_eq (k : ℕ) : (n (2 * k) : ℝ) / ((n (2 * k) : ℝ) + (m (2 * k) : ℝ)) = 1 / 3 := by
      have hev : Even (2 * k) := even_two_mul k
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      dsimp [n, m]; rw [ite_eq_left hev, ite_eq_left hev]; push_cast
      field_simp [hk_pos.ne']; ring
    have hodd_eq (k : ℕ) :
        (n (2 * k + 1) : ℝ) / ((n (2 * k + 1) : ℝ) + (m (2 * k + 1) : ℝ)) = 2 / 3 := by
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
      dsimp [n, m]; rw [ite_eq_right hnev, ite_eq_right hnev]; push_cast
      field_simp [hk_pos.ne']; ring
    have hc1 : γ = 1 / 3 := tendsto_nhds_unique (hγ.comp heven_top)
      (by simp_rw [Function.comp_def, heven_eq]; exact tendsto_const_nhds)
    have hc2 : γ = 2 / 3 := tendsto_nhds_unique (hγ.comp hodd_top)
      (by simp_rw [Function.comp_def, hodd_eq]; exact tendsto_const_nhds)
    linarith
  exact ⟨p, q, n, m, hp, hq, hpq, hj, (trueV1_pos_iff hp hq).mpr hpq,
    (trueV2_pos_iff hp hq).mpr hpq, hn, hm, hno_ratio,
    stream_jeffreysDiv_asymptotic_normality hp hq hpq hn hm,
    stream_jeffreysDiv_studentized_asymptotic_normality hp hq hpq hn hm⟩

end NonVacuityWitness

end Papers.arxiv_2309_13183

end
