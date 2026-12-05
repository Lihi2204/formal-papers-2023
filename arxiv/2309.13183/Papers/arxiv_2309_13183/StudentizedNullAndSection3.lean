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

public import PaperLib.Statistics.Asymptotic.MultivariateSalicru
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2309_13183.Defs
public import Papers.arxiv_2309_13183.PlugInVarianceAndSimplex
public import Papers.arxiv_2309_13183.NullChiSquaredTest
public import Papers.arxiv_2309_13183.NullDegeneracy

import Mathlib.Topology.ContinuousMap.Bounded.Basic
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Studentized Paper Statistic Disproof and Section 3 Simulation Contrast

This module continues `Papers.arxiv_2309_13183.NullDegeneracy` by formalizing the
studentized null limit disproof, the exact asymptotic Type-I rejection probability of the Gaussian
critical region `\eqref{RC}`, and the Section 3 binomial-tilt simulation instantiations and
fixed-threshold (`IV > 0.1`) power collapse.

## Main declarations

* `Papers.arxiv_2309_13183.null_studentized_paperStat_tendstoInDistribution`,
  `null_studentized_paperStat_not_tendstoInDistribution_gaussianReal_zero_one`:
  the studentized paper statistic converges in distribution to `\sqrt{W / 2}` for
  `W ~ chiSquaredMeasure (r - 1)` rather than `gaussianReal 0 1` (`2 ≤ r`).
* `Papers.arxiv_2309_13183.null_paperRCThreshold_reject_prob_tendsto_of_half_le`,
  `Papers.arxiv_2309_13183.null_paperRCThreshold_reject_prob_tendsto`: exact asymptotic Type-I
  rejection probability of `\eqref{RC}`, converging to `1` for `α ∈ [1/2, 1)` and to
  `1 - cdf (chiSquaredMeasure (r - 1)) (2 * (z_{1 - α}) ^ 2)` for `α ∈ (0, 1/2)`.
* `Papers.arxiv_2309_13183.binomTiltStdSimplex_ne_of_ne`,
  `Papers.arxiv_2309_13183.binomTilt_null_chiSquared_jDivergence`,
  `Papers.arxiv_2309_13183.binomTilt_alt_chiSquared_jDivergence_power`,
  `Papers.arxiv_2309_13183.fixed_threshold_power_collapse_vs_chiSquared_consistency`,
  `Papers.arxiv_2309_13183.siddiqi_fixed_threshold_power_collapse_binomTilt`: Section 3
  binomial-tilt instantiations (`θ₁ = 1/2`) and fixed-threshold (`IV > 0.1`) Type-I / power
  contrast.

## Source correspondence

* `sample.tex` lines 202–217 (Corollary 1 and `\eqref{RC}`) and
  lines 219–257 (Section 3 binomial-tilt simulation model and `IV > 0.1` fixed-threshold
  comparison).

## Formalization Notes

* Corollary 1 and `\eqref{RC}` in `sample.tex` (`arXiv:2309.13183`, lines 202–217): the
  studentized statistic converges to `\sqrt{W / 2}` (`W ~ \chi^2_{r-1}`) rather than
  `\mathcal{N}(0, 1)`, and the `\eqref{RC}` rejection probability fails to equal `\alpha`
  (`→ 1` for `1/2 ≤ α < 1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_13183

section NullDegeneracyDisproofs

private lemma measurable_sqrt_div_two : Measurable (fun w : ℝ ↦ √(w / 2)) :=
  Real.continuous_sqrt.measurable.comp (measurable_id.div_const 2)

private lemma null_joint_jDiv_plugInSigma_tendstoInDistribution
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2,
          ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2))
      l (fun ω' ↦ (W ω', 2 * W ω'))
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)) P' := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : Nonempty (Fin (r - 1)) := ⟨⟨0, by omega⟩⟩
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let θ : ℕ → (ℕ → Fin r) → EuclideanSpace ℝ (Fin (r - 1)) := fun k x ↦
    dropLastSimplex (streamSimplexOrSingle k x)
  have hclt := tendstoInDistribution_sqrt_mul_dropLastSimplex_orSingle p
  have h₁ := hclt.comp_tendsto hn
  have h₂ := hclt.comp_tendsto hm
  have hS := posDef_multinomialTruncCov hp
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin (r - 1)))
      (multivariateGaussian 0 (multinomialTruncCov p))
      (multivariateGaussian 0 (multinomialTruncCov p)) := HasLaw.id
  have hW' : HasLaw W (TauCeti.Probability.chiSquaredMeasure (Fintype.card (Fin (r - 1)))) P' := by
    simpa only [Fintype.card_fin] using hW
  have h₁_prod : TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦ √(n k : ℝ) • (θ (n k) ω.1 - dropLastSimplex p))
      l id (fun _ ↦ P.prod P) (multivariateGaussian 0 (multinomialTruncCov p)) := by
    have hm1 : ∀ k, Measurable (fun x : ℕ → Fin r ↦
        √(n k : ℝ) • (dropLastSimplex (streamSimplexOrSingle (n k) x) - dropLastSimplex p)) :=
      fun k ↦ ((measurable_dropLastSimplex_streamSimplexOrSingle (n k)).sub
        measurable_const).const_smul (√(n k : ℝ))
    refine ⟨fun k ↦ ((hm1 k).comp measurable_fst).aemeasurable, aemeasurable_id,
      h₁.tendsto.congr fun k ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    have heq : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(n k : ℝ) • (θ (n k) ω.1 - dropLastSimplex p)) =
        (fun x : ℕ → Fin r ↦ √(n k : ℝ) •
          (dropLastSimplex (streamSimplexOrSingle (n k) x) - dropLastSimplex p)) ∘ Prod.fst := rfl
    change P.map (fun x ↦ √(n k : ℝ) •
        (dropLastSimplex (streamSimplexOrSingle (n k) x) - dropLastSimplex p)) =
      (P.prod P).map (fun ω ↦ √(n k : ℝ) • (θ (n k) ω.1 - dropLastSimplex p))
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable (hm1 k).aemeasurable
        measurable_fst.aemeasurable, Measure.map_fst_prod]
    simp [measure_univ]
  have h₂_prod : TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦ √(m k : ℝ) • (θ (m k) ω.2 - dropLastSimplex p))
      l id (fun _ ↦ P.prod P) (multivariateGaussian 0 (multinomialTruncCov p)) := by
    have hm2 : ∀ k, Measurable (fun x : ℕ → Fin r ↦
        √(m k : ℝ) • (dropLastSimplex (streamSimplexOrSingle (m k) x) - dropLastSimplex p)) :=
      fun k ↦ ((measurable_dropLastSimplex_streamSimplexOrSingle (m k)).sub
        measurable_const).const_smul (√(m k : ℝ))
    refine ⟨fun k ↦ ((hm2 k).comp measurable_snd).aemeasurable, aemeasurable_id,
      h₂.tendsto.congr fun k ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    have heq : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(m k : ℝ) • (θ (m k) ω.2 - dropLastSimplex p)) =
        (fun x : ℕ → Fin r ↦ √(m k : ℝ) •
          (dropLastSimplex (streamSimplexOrSingle (m k) x) - dropLastSimplex p)) ∘ Prod.snd := rfl
    change P.map (fun x ↦ √(m k : ℝ) •
        (dropLastSimplex (streamSimplexOrSingle (m k) x) - dropLastSimplex p)) =
      (P.prod P).map (fun ω ↦ √(m k : ℝ) • (θ (m k) ω.2 - dropLastSimplex p))
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable (hm2 k).aemeasurable
        measurable_snd.aemeasurable, Measure.map_snd_prod]
    simp [measure_univ]
  have hcons₁ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤ ‖θ (n k) ω.1 - dropLastSimplex p‖}) l (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)) h₁_prod hε
  have hcons₂ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤ ‖θ (m k) ω.2 - dropLastSimplex p‖}) l (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)) h₂_prod hε
  have hZ := ProbabilityTheory.tendstoInDistribution_twoSample_sub_multivariateGaussian
    hS.posSemidef hn hm h₁ h₂ hZ₀
  have hZ_swap : TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1))
      l id (fun _ ↦ P.prod P) (multivariateGaussian 0 (multinomialTruncCov p)) := by
    have hsw := ProbabilityTheory.tendstoInDistribution_twoSample_sub_multivariateGaussian
      hS.posSemidef hm hn h₂ h₁ hZ₀
    have hm_sw : ∀ k, Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
          (θ (m k) ω.2 - θ (n k) ω.1)) := fun k ↦
      (((measurable_dropLastSimplex_streamSimplexOrSingle (m k)).comp measurable_snd).sub
        ((measurable_dropLastSimplex_streamSimplexOrSingle (n k)).comp
          measurable_fst)).const_smul
        (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))))
    refine ⟨fun k ↦ (hm_sw k).aemeasurable, aemeasurable_id, hsw.tendsto.congr fun k ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    have hm_map : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
          (θ (m k) ω.1 - θ (n k) ω.2)) :=
      (((measurable_dropLastSimplex_streamSimplexOrSingle (m k)).comp measurable_fst).sub
        ((measurable_dropLastSimplex_streamSimplexOrSingle (n k)).comp
          measurable_snd)).const_smul
        (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))))
    have heq : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1)) =
        (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
          √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
            (θ (m k) ω.1 - θ (n k) ω.2)) ∘ Prod.swap := rfl
    change (P.prod P).map (fun ω ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.1 - θ (n k) ω.2)) =
      (P.prod P).map (fun ω ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1))
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable hm_map.aemeasurable
        measurable_swap.aemeasurable, Measure.prod_swap]
  let Q : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    mahalanobisForm (multinomialTruncCov p)
      (√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) • (θ (n k) ω.1 - θ (m k) ω.2))
  have hQ_dist : TendstoInDistribution Q l W (fun _ ↦ P.prod P) P' := by
    have hQ := hZ.continuous_comp (g := mahalanobisForm (multinomialTruncCov p))
      (continuous_mahalanobisForm (multinomialTruncCov p))
    have hQ_law := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
    exact (tendstoInDistribution_congr_law hQ_law.aemeasurable hW'.aemeasurable
      (hQ_law.map_eq.trans hW'.map_eq.symm)).mp hQ
  have hD_diagJ : ∀ᶠ x in 𝓝 (dropLastSimplex p), jeffreysSimplexContrast x x = 0 :=
    .of_forall fun x ↦ by simp [jeffreysSimplexContrast_def, jeffreysScalarPhi_self]
  have hD_diagV : ∀ᶠ x in 𝓝 (dropLastSimplex p), plugInPaperV1Contrast x x = 0 := by
    have hpos : ∀ᶠ x in 𝓝 (dropLastSimplex p), ∀ j : Fin r, 0 < embedSimplexVec x j :=
      eventually_all.mpr fun j ↦
        ((continuous_embedSimplexVec j).continuousAt.eventually
          (lt_mem_nhds (by simpa using hp j)))
    exact hpos.mono fun x hx ↦ plugInPaperV1Contrast_self (stdSimplex_one_le p) hx
  have hD_quadV : Tendsto (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      (plugInPaperV1Contrast q.1 q.2 -
        (2 * (1 / 4 : ℝ))⁻¹ * mahalanobisForm (multinomialTruncCov p) (q.1 - q.2)) /
        ‖q.1 - q.2‖ ^ 2)
      (𝓝 (dropLastSimplex p, dropLastSimplex p) ⊓ 𝓟 {q | q.1 ≠ q.2}) (𝓝 0) := by
    simpa only [show (2 * (1 / 4 : ℝ))⁻¹ = 2 by norm_num] using
      plugInPaperV1Contrast_quad_error p hp
  have herrJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤
      |twoSampleDivergenceStat (n k) (m k) (1 / 2) jeffreysSimplexContrast
          (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|}) l (𝓝 0) := fun ε hε ↦
    tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge
      (by norm_num) hcons₁ hcons₂ hZ hD_diagJ (tendsto_jeffreysSimplexContrast_quad hp) hε
  have herrV₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤
      |twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
          (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|}) l (𝓝 0) := fun ε hε ↦
    tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge
      (by norm_num) hcons₁ hcons₂ hZ hD_diagV hD_quadV hε
  have herrV₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤
      |twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
          (θ (m k) ω.2) (θ (n k) ω.1) -
        mahalanobisForm (multinomialTruncCov p)
          (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
            (θ (m k) ω.2 - θ (n k) ω.1))|}) l (𝓝 0) := fun ε hε ↦
    tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge
      (by norm_num) hcons₂ hcons₁ hZ_swap hD_diagV hD_quadV hε
  have hdiag_dist : TendstoInDistribution (fun k ω ↦ (Q k ω, 2 * Q k ω))
      l (fun ω' ↦ (W ω', 2 * W ω')) (fun _ ↦ P.prod P) P' :=
    hQ_dist.continuous_comp (g := fun w : ℝ ↦ (w, 2 * w))
      (continuous_id.prodMk (continuous_const.mul continuous_id))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiag_dist
    (fun k ↦ (((measurable_streamJeffreysDiv (n k) (m k)).const_mul _).prodMk
      ((measurable_streamPlugInSigmaHat (n k) (m k)).const_mul _)).aemeasurable)
    fun ε hε ↦ ?_
  have h1 := herrJ ε hε
  have h2 := herrV₁ (ε / 4) (by positivity)
  have h3 := herrV₂ (ε / 4) (by positivity)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using h1.add (h2.add h3))
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
  have hunion := measureReal_union_le (μ := P.prod P)
    {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ε ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 2) jeffreysSimplexContrast
        (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|}
    ({ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ε / 4 ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
        (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|} ∪
    {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ε / 4 ≤ |twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
        (θ (m k) ω.2) (θ (n k) ω.1) -
        mahalanobisForm (multinomialTruncCov p)
          (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
            (θ (m k) ω.2 - θ (n k) ω.1))|})
  have hunion2 := measureReal_union_le (μ := P.prod P)
    {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ε / 4 ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
        (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|}
    {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ε / 4 ≤ |twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
        (θ (m k) ω.2) (θ (n k) ω.1) -
        mahalanobisForm (multinomialTruncCov p)
          (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
            (θ (m k) ω.2 - θ (n k) ω.1))|}
  have hmono : (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ε ≤ dist
        (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2,
          ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2)
        (Q k ω, 2 * Q k ω)} ≤
      (P.prod P).real
        ({ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 2) jeffreysSimplexContrast
            (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|} ∪
        ({ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε / 4 ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
            (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|} ∪
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε / 4 ≤ |twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
            (θ (m k) ω.2) (θ (n k) ω.1) -
            mahalanobisForm (multinomialTruncCov p)
              (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
                (θ (m k) ω.2 - θ (n k) ω.1))|})) := by
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P.prod P) _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hmah_symm : mahalanobisForm (multinomialTruncCov p)
        (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1)) =
        Q k ω := by
      have hvec : √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
          (θ (m k) ω.2 - θ (n k) ω.1) =
          -(√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) •
            (θ (n k) ω.1 - θ (m k) ω.2)) := by
        rw [mul_comm (m k : ℝ) (n k : ℝ), add_comm (m k : ℝ) (n k : ℝ), ← smul_neg, neg_sub]
      rw [hvec, mahalanobisForm_neg]
    have hJ_eq : ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 =
        twoSampleDivergenceStat (n k) (m k) (1 / 2) jeffreysSimplexContrast
          (θ (n k) ω.1) (θ (m k) ω.2) := by
      simp only [twoSampleDivergenceStat_def, θ, streamSimplexOrSingle_eq_of_pos hnk,
        streamSimplexOrSingle_eq_of_pos hmk, jeffreysSimplexContrast_streamSimplex hnk hmk]
      ring
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr hmk
    have hnm_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) := add_pos hn_pos hm_pos
    have hS_eq : ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 =
        ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * twoSampleDivergenceStat (n k) (m k) (1 / 4)
          plugInPaperV1Contrast (θ (n k) ω.1) (θ (m k) ω.2)) +
        ((n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * twoSampleDivergenceStat (m k) (n k) (1 / 4)
          plugInPaperV1Contrast (θ (m k) ω.2) (θ (n k) ω.1)) := by
      simp only [streamPlugInSigmaHat_def, dite_eq_left hnk, dite_eq_left hmk,
        plugInPaperSigmaHat_def, plugInPaperV2_def, twoSampleDivergenceStat_def, θ,
        streamSimplexOrSingle_eq_of_pos hnk, streamSimplexOrSingle_eq_of_pos hmk,
        plugInPaperV1Contrast_streamSimplex]
      field_simp [hnm_pos.ne']
      ring
    have hdJ : |((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 - Q k ω| < ε := by
      rw [hJ_eq]; exact hnot.1
    have hdS : |((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 - 2 * Q k ω| < ε := by
      have hT_split : 2 * Q k ω =
          ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * Q k ω) +
          ((n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * Q k ω) := by
        field_simp [hnm_pos.ne']; ring
      let d₁ := twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
        (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω
      let d₂ := twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
        (θ (m k) ω.2) (θ (n k) ω.1) - Q k ω
      have hd1 : |d₁| < ε / 4 := hnot.2.1
      have hd2 : |d₂| < ε / 4 := by
        have h' := hnot.2.2
        rwa [hmah_symm] at h'
      have hm_le : (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) ≤ 1 :=
        (div_le_one hnm_pos).mpr (le_add_of_nonneg_left hn_pos.le)
      have hn_le : (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) ≤ 1 :=
        (div_le_one hnm_pos).mpr (le_add_of_nonneg_right hm_pos.le)
      have hd1_eq : twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
          (θ (n k) ω.1) (θ (m k) ω.2) = d₁ + Q k ω := by dsimp [d₁]; ring
      have hd2_eq : twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
          (θ (m k) ω.2) (θ (n k) ω.1) = d₂ + Q k ω := by dsimp [d₂]; ring
      rw [hS_eq, hT_split]
      change |((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * twoSampleDivergenceStat (n k) (m k)
            (1 / 4) plugInPaperV1Contrast (θ (n k) ω.1) (θ (m k) ω.2)) +
          (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * twoSampleDivergenceStat (m k) (n k)
            (1 / 4) plugInPaperV1Contrast (θ (m k) ω.2) (θ (n k) ω.1))) -
        ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q k ω) +
          (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q k ω))| < ε
      rw [hd1_eq, hd2_eq]
      have hsub_eq : (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * (d₁ + Q k ω)) +
            (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * (d₂ + Q k ω)) -
          ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q k ω) +
            (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q k ω)) =
          (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₁) +
          (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₂) := by ring
      calc |((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * (d₁ + Q k ω)) +
              (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * (d₂ + Q k ω))) -
            ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q k ω) +
              (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q k ω))|
          = |(m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₁) +
              (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₂)| := congrArg abs hsub_eq
        _ ≤ |(m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₁)| +
              |(n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₂)| := abs_add_le _ _
        _ = (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * |d₁|) +
              (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * |d₂|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (div_nonneg hm_pos.le hnm_pos.le),
              abs_of_nonneg (div_nonneg hn_pos.le hnm_pos.le), abs_of_pos two_pos]
        _ ≤ 1 * (2 * |d₁|) + 1 * (2 * |d₂|) := by gcongr
        _ < 1 * (2 * (ε / 4)) + 1 * (2 * (ε / 4)) := by linarith
        _ = ε := by ring
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hω
    exact not_lt_of_ge hω (max_lt hdJ hdS)
  have htot : (P.prod P).real
      ({ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 2) jeffreysSimplexContrast
          (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|} ∪
      ({ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε / 4 ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
          (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|} ∪
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε / 4 ≤ |twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
          (θ (m k) ω.2) (θ (n k) ω.1) -
          mahalanobisForm (multinomialTruncCov p)
            (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
              (θ (m k) ω.2 - θ (n k) ω.1))|})) ≤
      (P.prod P).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 2) jeffreysSimplexContrast
            (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|} +
      ((P.prod P).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε / 4 ≤ |twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
            (θ (n k) ω.1) (θ (m k) ω.2) - Q k ω|} +
      (P.prod P).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε / 4 ≤ |twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
            (θ (m k) ω.2) (θ (n k) ω.1) -
            mahalanobisForm (multinomialTruncCov p)
              (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
                (θ (m k) ω.2 - θ (n k) ω.1))|}) := by
    linarith [hunion, hunion2]
  exact hmono.trans htot

/-- Under $H_0 : p = q$ with `2 ≤ r`, the studentized paper statistic `paperStudentizedStat n m`
converges in distribution to `√(W / 2)` where `W ~ chiSquaredMeasure (r - 1)`. -/
theorem null_studentized_paperStat_tendstoInDistribution
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦ paperStudentizedStat (n k) (m k) ω.1 ω.2)
      l (fun ω' ↦ √(W ω' / 2))
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)) P' := by
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  have hpair := null_joint_jDiv_plugInSigma_tendstoInDistribution hr hp hn hm hW
  refine ⟨fun k ↦ (measurable_paperStudentizedStat (n k) (m k)).aemeasurable,
    measurable_sqrt_div_two.comp_aemeasurable hW.aemeasurable, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun F ↦ ?_
  let M : ℝ := 2 * ‖F‖ + 1
  have hF_bdd : ∀ x y : ℝ, |F x - F y| ≤ M := fun x y ↦ by
    have hx : |F x| ≤ ‖F‖ := by
      simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x
    have hy : |F y| ≤ ‖F‖ := by
      simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm y
    have hxy := (abs_sub (F x) (F y)).trans (add_le_add hx hy)
    linarith
  have hF_cont : Continuous F := F.continuous
  have hW_pos : ∀ᵐ ω' ∂P', 0 < W ω' := by
    have hae := TauCeti.Probability.ae_pos_chiSquaredMeasure (k := ((r - 1 : ℕ) : ℝ))
      (Nat.cast_pos.mpr (by omega))
    rw [← hW.map_eq] at hae
    exact (ae_map_iff hW.aemeasurable measurableSet_Ioi).mp hae
  have hW_int : Integrable (fun ω' ↦ F (√(W ω' / 2))) P' := by
    exact Integrable.of_bound (hF_cont.measurable.comp_aemeasurable
      (measurable_sqrt_div_two.comp_aemeasurable hW.aemeasurable)).aestronglyMeasurable
      (‖F 0‖ + M) (ae_of_all _ fun ω' ↦ by
        simp only [Real.norm_eq_abs]
        linarith [hF_bdd (√(W ω' / 2)) 0,
          abs_sub_abs_le_abs_sub (F (√(W ω' / 2))) (F 0)])
  have hδ_lim : Tendsto (fun δ : ℝ ↦ P'.real {ω' | 2 * W ω' ≤ δ}) (𝓝[>] 0) (𝓝 0) := by
    have hcdf_0 : P'.real {ω' | W ω' ≤ 0} = 0 := by
      have hset : {ω' | W ω' ≤ 0} =ᵐ[P'] (∅ : Set Ω') := by
        filter_upwards [hW_pos] with ω' hω'
        simp [not_le.mpr hω']
      rw [measureReal_congr hset, measureReal_empty]
    have hcont : Continuous (cdf (P'.map W)) := by
      let _ : NullSingletonClass (P'.map W) :=
        hW.map_eq.symm ▸ TauCeti.Probability.nullSingletonClass_chiSquaredMeasure
          (Nat.cast_pos.mpr (by omega))
      exact Measure.continuous_cdf_of_noAtoms (P'.map W)
    have ht : Tendsto (fun δ : ℝ ↦ cdf (P'.map W) (δ / 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (cdf (P'.map W) 0)) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ cdf (P'.map W) (δ / 2)) (0 : ℝ) :=
        hcont.continuousAt.comp ((continuousAt_id : ContinuousAt id (0 : ℝ)).div_const 2)
      have hc' : Tendsto (fun δ : ℝ ↦ cdf (P'.map W) (δ / 2)) (𝓝 (0 : ℝ))
          (𝓝 (cdf (P'.map W) 0)) := by
        simpa only [zero_div] using hc.tendsto
      exact hc'.mono_left nhdsWithin_le_nhds
    have hc0 : cdf (P'.map W) 0 = 0 := by
      rw [Measure.cdf_map P' W hW.aemeasurable 0]
      exact hcdf_0
    rw [hc0] at ht
    refine ht.congr fun δ ↦ ?_
    rw [Measure.cdf_map P' W hW.aemeasurable (δ / 2)]
    congr 1; ext ω'; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ_lim_lt⟩ : ∃ δ > 0, M * P'.real {ω' | 2 * W ω' ≤ δ} < ε / 6 := by
    obtain ⟨δ, hδ⟩ := ((hδ_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / (6 * M)))).and
      self_mem_nhdsWithin).exists
    refine ⟨δ, hδ.2, ?_⟩
    have h1 := hδ.1
    rw [lt_div_iff₀ (by positivity : 0 < 6 * M)] at h1
    linarith
  let gδ : ℝ × ℝ → ℝ := fun p ↦ p.1 / √(max p.2 δ)
  have hgδ_cont : Continuous gδ :=
    continuous_fst.div (Real.continuous_sqrt.comp (continuous_snd.max continuous_const))
      fun p ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ_pos (le_max_right _ _))).ne'
  have hgδ_dist := hpair.continuous_comp hgδ_cont
  have hgδ_int : Tendsto (fun k ↦ ∫ x, F x ∂((P.prod P).map (fun ω ↦
      gδ (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2,
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2))))
      l (𝓝 (∫ x, F x ∂(P'.map (fun ω' ↦ gδ (W ω', 2 * W ω'))))) := by
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hgδ_dist.tendsto) F
  have hdiff_lim : |∫ x, F x ∂(P'.map (fun ω' ↦ gδ (W ω', 2 * W ω'))) -
      ∫ x, F x ∂(P'.map (fun ω' ↦ √(W ω' / 2)))| < ε / 3 := by
    have hm_g : AEMeasurable (fun ω' ↦ gδ (W ω', 2 * W ω')) P' :=
      hgδ_cont.measurable.comp_aemeasurable (hW.aemeasurable.prodMk (hW.aemeasurable.const_mul 2))
    have hm_s : AEMeasurable (fun ω' ↦ √(W ω' / 2)) P' :=
      measurable_sqrt_div_two.comp_aemeasurable hW.aemeasurable
    have h_int_g : Integrable (fun ω' ↦ F (gδ (W ω', 2 * W ω'))) P' :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hm_g).aestronglyMeasurable
        (‖F 0‖ + M) (ae_of_all _ fun ω' ↦ by
          simp only [Real.norm_eq_abs]
          linarith [hF_bdd (gδ (W ω', 2 * W ω')) 0,
            abs_sub_abs_le_abs_sub (F (gδ (W ω', 2 * W ω'))) (F 0)])
    rw [integral_map hm_g hF_cont.aestronglyMeasurable,
      integral_map hm_s hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_g hW_int]
    have hset_eq : ∀ ω' : Ω', ¬ 2 * W ω' ≤ δ →
        F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2)) = 0 := by
      intro ω' hgt
      have h2w : δ < 2 * W ω' := not_le.mp hgt
      have hw_pos : 0 < W ω' := by linarith
      have hg_eq : gδ (W ω', 2 * W ω') = √(W ω' / 2) := by
        dsimp [gδ]
        rw [max_eq_left h2w.le]
        have heq : √(2 * W ω') = √2 * √(W ω') := Real.sqrt_mul zero_le_two _
        rw [heq, show √(W ω' / 2) = √(W ω') / √2 from Real.sqrt_div hw_pos.le 2]
        have hsqw : √(W ω') * √(W ω') = W ω' := Real.mul_self_sqrt hw_pos.le
        have hne2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hnew : √(W ω') ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
        rw [div_eq_div_iff (mul_ne_zero hne2 hnew) hne2]
        calc W ω' * √2 = (√(W ω') * √(W ω')) * √2 := by rw [hsqw]
          _ = √(W ω') * (√2 * √(W ω')) := by ring
      rw [hg_eq, sub_self]
    have hS_meas : NullMeasurableSet {ω' | 2 * W ω' ≤ δ} P' :=
      nullMeasurableSet_le (hW.aemeasurable.const_mul 2) aemeasurable_const
    have hnorm_le : ‖∫ ω', F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2)) ∂P'‖ ≤
        M * P'.real {ω' | 2 * W ω' ≤ δ} := by
      calc ‖∫ ω', F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2)) ∂P'‖
          ≤ ∫ ω', |F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2))| ∂P' := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun ω' ↦ F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2)))
        _ = (∫ ω' in {ω' | 2 * W ω' ≤ δ},
              |F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2))| ∂P') +
            ∫ ω' in {ω' | 2 * W ω' ≤ δ}ᶜ,
              |F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2))| ∂P' :=
            (integral_add_compl₀ hS_meas (h_int_g.sub hW_int).norm).symm
        _ = ∫ ω' in {ω' | 2 * W ω' ≤ δ},
              |F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2))| ∂P' := by
            have hz : ∫ ω' in {ω' | 2 * W ω' ≤ δ}ᶜ,
                |F (gδ (W ω', 2 * W ω')) - F (√(W ω' / 2))| ∂P' = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun ω' hω' ↦ by
                simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω'
                rw [hset_eq ω' hω', abs_zero]
            rw [hz, add_zero]
        _ ≤ ∫ _ in {ω' | 2 * W ω' ≤ δ}, M ∂P' :=
            setIntegral_mono ((h_int_g.sub hW_int).norm.integrableOn) integrableOn_const
              fun ω' ↦ hF_bdd _ _
        _ = M * P'.real {ω' | 2 * W ω' ≤ δ} := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
              Set.univ_inter, smul_eq_mul]; ring
    rw [Real.norm_eq_abs] at hnorm_le
    linarith
  have hS_lim : Tendsto (fun k ↦ (P.prod P).real {ω |
      ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ}) l
      (𝓝 (P'.real {ω' | 2 * W ω' ≤ δ})) := by
    have hscaled :=
      scaled_streamPlugInSigmaHat_tendstoInDistribution_two_mul_chiSquared hr hp hn hm hW
    have hm_2W : AEMeasurable (fun ω' ↦ 2 * W ω') P' := hW.aemeasurable.const_mul 2
    have hcont_at : ContinuousAt (cdf (P'.map (fun ω' ↦ 2 * W ω'))) δ := by
      have hmap : P'.map (fun ω' ↦ 2 * W ω') =
          (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map (2 * ·) := by
        rw [← hW.map_eq, AEMeasurable.map_map_of_aemeasurable
          (measurable_const_mul (2 : ℝ)).aemeasurable hW.aemeasurable]
        rfl
      have : NullSingletonClass (P'.map (fun ω' ↦ 2 * W ω')) := by
        rw [hmap]
        have _ := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure
          (k := ((r - 1 : ℕ) : ℝ)) (Nat.cast_pos.mpr (by omega))
        refine ⟨fun y ↦ ?_⟩
        rw [Measure.map_apply (measurable_const_mul (2 : ℝ)) (measurableSet_singleton y)]
        have hpre : (fun x : ℝ ↦ 2 * x) ⁻¹' {y} = {y / 2} := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        rw [hpre, measure_singleton]
      exact (Measure.continuous_cdf_of_noAtoms _).continuousAt
    have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hscaled.tendsto hcont_at
    simp only [ProbabilityMeasure.coe_mk] at hcdf
    have hlim_eq : cdf (P'.map (fun ω' ↦ 2 * W ω')) δ = P'.real {ω' | 2 * W ω' ≤ δ} := by
      rw [Measure.cdf_map P' (fun ω' ↦ 2 * W ω') hm_2W δ]; rfl
    rw [hlim_eq] at hcdf
    refine hcdf.congr fun k ↦ ?_
    rw [Measure.cdf_map (P.prod P) _
      ((measurable_streamPlugInSigmaHat (n k) (m k)).const_mul _).aemeasurable δ]
    rfl
  have hev_S : ∀ᶠ k in l, M * (P.prod P).real {ω |
      ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ} < ε / 3 := by
    have hmul : Tendsto (fun k ↦ M * (P.prod P).real {ω |
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ}) l
        (𝓝 (M * P'.real {ω' | 2 * W ω' ≤ δ})) :=
      tendsto_const_nhds.mul hS_lim
    exact hmul.eventually (gt_mem_nhds (by linarith))
  have hev_gδ : ∀ᶠ k in l, |∫ x, F x ∂((P.prod P).map (fun ω ↦
      gδ (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2,
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2))) -
      ∫ x, F x ∂(P'.map (fun ω' ↦ gδ (W ω', 2 * W ω')))| < ε / 3 :=
    hgδ_int.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0, hev_S, hev_gδ] with
    k hnk hmk hkS hkg
  simp only [ProbabilityMeasure.coe_mk, Real.dist_eq] at hkg ⊢
  have hcomp_k : |∫ x, F x ∂((P.prod P).map (fun ω ↦
        paperStudentizedStat (n k) (m k) ω.1 ω.2)) -
      ∫ x, F x ∂((P.prod P).map (fun ω ↦
        gδ (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2,
          ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2)))| ≤
      M * (P.prod P).real {ω | ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ} := by
    let Y := fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ paperStudentizedStat (n k) (m k) ω.1 ω.2
    let Yg := fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
      gδ (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2,
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2)
    have hmY : AEMeasurable Y (P.prod P) :=
      (measurable_paperStudentizedStat (n k) (m k)).aemeasurable
    have hmYg : AEMeasurable Yg (P.prod P) :=
      (hgδ_cont.measurable.comp
        (((measurable_streamJeffreysDiv (n k) (m k)).const_mul _).prodMk
          ((measurable_streamPlugInSigmaHat (n k) (m k)).const_mul _))).aemeasurable
    have h_int_Y : Integrable (fun ω ↦ F (Y ω)) (P.prod P) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hmY).aestronglyMeasurable
        (‖F 0‖ + M) (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs]
          linarith [hF_bdd (Y ω) 0, abs_sub_abs_le_abs_sub (F (Y ω)) (F 0)])
    have h_int_Yg : Integrable (fun ω ↦ F (Yg ω)) (P.prod P) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hmYg).aestronglyMeasurable
        (‖F 0‖ + M) (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs]
          linarith [hF_bdd (Yg ω) 0, abs_sub_abs_le_abs_sub (F (Yg ω)) (F 0)])
    rw [integral_map hmY hF_cont.aestronglyMeasurable,
      integral_map hmYg hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_Y h_int_Yg]
    have h_eq_off : ∀ ω, ¬ (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ) → Y ω = Yg ω := by
      intro ω hgt
      have ha_pos : 0 < (n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) := by positivity
      have hs_gt : δ < ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 := not_le.mp hgt
      have hsig_pos : 0 < streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 := by nlinarith
      dsimp [Y, Yg, gδ]
      rw [paperStudentizedStat_def, ite_eq_left hsig_pos, max_eq_left hs_gt.le,
        Real.sqrt_mul ha_pos.le]
      have hsq_pos : 0 < √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) :=
        Real.sqrt_pos.mpr ha_pos
      have hsig_sq_pos : 0 < √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) :=
        Real.sqrt_pos.mpr hsig_pos
      have hsq_a : √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) =
          ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) :=
        Real.mul_self_sqrt ha_pos.le
      rw [div_eq_div_iff hsig_sq_pos.ne' (mul_ne_zero hsq_pos.ne' hsig_sq_pos.ne')]
      calc √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2 *
            (√((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2))
          = (√((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2 *
            √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) := by ring
        _ = ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2 *
            √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) := by rw [hsq_a]
    have hS_m : MeasurableSet {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ} :=
      measurableSet_le ((measurable_streamPlugInSigmaHat (n k) (m k)).const_mul _) measurable_const
    calc |∫ ω, F (Y ω) - F (Yg ω) ∂(P.prod P)|
        ≤ ∫ ω, |F (Y ω) - F (Yg ω)| ∂(P.prod P) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ F (Y ω) - F (Yg ω))
      _ = (∫ ω in {ω | ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ}, |F (Y ω) - F (Yg ω)| ∂(P.prod P)) +
          ∫ ω in {ω | ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ}ᶜ,
            |F (Y ω) - F (Yg ω)| ∂(P.prod P) :=
          (integral_add_compl hS_m (h_int_Y.sub h_int_Yg).norm).symm
      _ = ∫ ω in {ω | ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ}, |F (Y ω) - F (Yg ω)| ∂(P.prod P) := by
          have hz : ∫ ω in {ω | ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ}ᶜ,
              |F (Y ω) - F (Yg ω)| ∂(P.prod P) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
              simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
              rw [h_eq_off ω hω, sub_self, abs_zero]
          rw [hz, add_zero]
      _ ≤ ∫ _ in {ω | ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ}, M ∂(P.prod P) :=
          setIntegral_mono ((h_int_Y.sub h_int_Yg).norm.integrableOn) integrableOn_const
            fun ω ↦ hF_bdd _ _
      _ = M * (P.prod P).real {ω | ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ δ} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]; ring
  calc |∫ x, F x ∂((P.prod P).map (fun ω ↦ paperStudentizedStat (n k) (m k) ω.1 ω.2)) -
        ∫ x, F x ∂(P'.map (fun ω' ↦ √(W ω' / 2)))|
      ≤ |∫ x, F x ∂((P.prod P).map (fun ω ↦ paperStudentizedStat (n k) (m k) ω.1 ω.2)) -
          ∫ x, F x ∂((P.prod P).map (fun ω ↦
            gδ (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
                streamJeffreysDiv (n k) (m k) ω.1 ω.2,
              ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
                streamPlugInSigmaHat (n k) (m k) ω.1 ω.2)))| +
        |∫ x, F x ∂((P.prod P).map (fun ω ↦
            gδ (((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
                streamJeffreysDiv (n k) (m k) ω.1 ω.2,
              ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
                streamPlugInSigmaHat (n k) (m k) ω.1 ω.2))) -
          ∫ x, F x ∂(P'.map (fun ω' ↦ gδ (W ω', 2 * W ω')))| +
        |∫ x, F x ∂(P'.map (fun ω' ↦ gδ (W ω', 2 * W ω'))) -
          ∫ x, F x ∂(P'.map (fun ω' ↦ √(W ω' / 2)))| :=
        (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- Under $H_0 : p = q$ with `2 ≤ r`, the studentized paper statistic `paperStudentizedStat n m`
does **not** converge in distribution to `gaussianReal 0 1` (its limit is supported on `[0, ∞)`
whereas `gaussianReal 0 1` assigns mass `1 / 2` to `(-∞, 0)`). -/
theorem null_studentized_paperStat_not_tendstoInDistribution_gaussianReal_zero_one
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) :
    ¬ TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦ paperStudentizedStat (n k) (m k) ω.1 ω.2)
      l (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p))
      (gaussianReal 0 1) := by
  intro hgauss
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (r - 1))
  have hsqrt := null_studentized_paperStat_tendstoInDistribution hr hp hn hm
    (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)))
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let P_prod := (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)
  have h1 : Tendsto (fun k ↦ cdf (P_prod.map (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
      paperStudentizedStat (n k) (m k) ω.1 ω.2)) (-1)) l (𝓝 (cdf (gaussianReal 0 1) (-1))) := by
    have hcont : ContinuousAt (cdf ((gaussianReal 0 1).map id)) (-1) := by
      rw [Measure.map_id]
      exact (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using
      ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hgauss.tendsto hcont
  have h2 : Tendsto (fun k ↦ cdf (P_prod.map (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
      paperStudentizedStat (n k) (m k) ω.1 ω.2)) (-1)) l
      (𝓝 (cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
        (fun ω' : ℝ ↦ √(id ω' / 2))) (-1))) := by
    have hcont : ContinuousAt (cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
        (fun ω' : ℝ ↦ √(id ω' / 2)))) (-1) := by
      let pm : ProbabilityMeasure ℝ :=
        ⟨(TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
          (fun ω' : ℝ ↦ √(id ω' / 2)),
          (Measure.isProbabilityMeasure_map_iff
            (measurable_sqrt_div_two.comp measurable_id).aemeasurable).mpr inferInstance⟩
      change ContinuousAt (cdf (pm : Measure ℝ)) (-1)
      rw [Measure.continuousAt_cdf_iff]
      have hsing : ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
          (fun w : ℝ ↦ √(w / 2))) {(-1 : ℝ)} = 0 := by
        rw [Measure.map_apply measurable_sqrt_div_two (measurableSet_singleton _)]
        have hpre : (fun w : ℝ ↦ √(w / 2)) ⁻¹' {(-1 : ℝ)} = ∅ := by
          ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          exact ne_of_gt (lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _))
        rw [hpre, measure_empty]
      exact hsing
    simpa only [ProbabilityMeasure.coe_mk] using
      ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hsqrt.tendsto hcont
  have heq : cdf (gaussianReal 0 1) (-1) =
      cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
        (fun ω' : ℝ ↦ √(id ω' / 2))) (-1) :=
    tendsto_nhds_unique h1 h2
  have hchi0 : cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
      (fun ω' : ℝ ↦ √(id ω' / 2))) (-1) = 0 := by
    have heq_f : (fun ω' : ℝ ↦ √(id ω' / 2)) = (fun w : ℝ ↦ √(w / 2)) := rfl
    rw [heq_f, Measure.cdf_map _ _ measurable_sqrt_div_two.aemeasurable (-1)]
    have hset : (fun w : ℝ ↦ √(w / 2)) ⁻¹' Iic (-1) = ∅ := by
      ext w; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)
    rw [hset, measureReal_empty]
  have hgauss_pos : 0 < cdf (gaussianReal 0 1) (-1) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
    have hneg1 : -1 < TauCeti.Real.erf (-1 / √2) := TauCeti.Real.neg_one_lt_erf _
    linarith
  linarith

/-- Exact asymptotic Type-I rejection probability of `\eqref{RC}` for `α ∈ [1/2, 1)`:
because `paperRCThreshold ≤ 0` when `1/2 ≤ α < 1` while `streamJeffreysDiv > 0` with probability
`→ 1` (for `2 ≤ r`), the nominal level-`α` Gaussian critical region rejects with asymptotic
probability `1` under $H_0 : p = q$. -/
theorem null_paperRCThreshold_reject_prob_tendsto_of_half_le
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα₁ : α < 1) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          paperRCThreshold (n k) (m k) α ω.1 ω.2 <
            streamJeffreysDiv (n k) (m k) ω.1 ω.2})
      l (𝓝 1) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (r - 1))
  have hk_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchi := null_chiSquared_jDivergence_tendstoInDistribution hr hp hn hm
    (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)))
  have hprob_le0 : Tendsto (fun k ↦ (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ 0}) l (𝓝 0) := by
    let _ : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) :=
      TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk_pos
    have hcont0 : ContinuousAt (cdf (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)))
        0 :=
      (Measure.continuous_cdf_of_noAtoms _).continuousAt
    have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hchi.tendsto
      (by simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using hcont0)
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hcdf
    have h0 : cdf (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) 0 = 0 := by
      rw [cdf_eq_real]
      have hae := TauCeti.Probability.ae_pos_chiSquaredMeasure hk_pos
      have hset : (Iic (0 : ℝ)) =ᵐ[TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)]
          (∅ : Set ℝ) := by
        filter_upwards [hae] with x hx; simp [not_le.mpr hx]
      rw [measureReal_congr hset, measureReal_empty]
    rw [h0] at hcdf
    refine hcdf.congr fun k ↦ ?_
    rw [Measure.cdf_map (P.prod P) _
      ((measurable_streamJeffreysDiv (n k) (m k)).const_mul _).aemeasurable 0]
    rfl
  have hthresh_nonpos : ∀ (k : ι) (ω : (ℕ → Fin r) × (ℕ → Fin r)),
      paperRCThreshold (n k) (m k) α ω.1 ω.2 ≤ 0 := by
    intro k ω
    rw [paperRCThreshold_def]
    have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα₁, by linarith⟩
    rw [TauCeti.Probability.quantile_gaussianReal 0 _ h1α, zero_add]
    have herf : Real.erfInv (2 * (1 - α) - 1) ≤ 0 := by
      have hmem : 2 * (1 - α) - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [Real.erfInv_le_iff hmem, TauCeti.Real.erf_zero]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) herf
  have hsub : ∀ᶠ k in l, (1 : ℝ) - (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ 0} ≤
      (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        paperRCThreshold (n k) (m k) α ω.1 ω.2 <
          streamJeffreysDiv (n k) (m k) ω.1 ω.2} := by
    filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
    have hm0 : MeasurableSet {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ 0} :=
      measurableSet_le ((measurable_streamJeffreysDiv (n k) (m k)).const_mul _) measurable_const
    have hcomp : 1 - (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ 0} =
        (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          0 < ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2} := by
      have hset : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          0 < ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2} =
          {ω : (ℕ → Fin r) × (ℕ → Fin r) |
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ 0}ᶜ := by
        ext ω; simp [not_le]
      rw [hset, measureReal_compl hm0, probReal_univ]
    rw [hcomp]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hf : 0 < (n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) := by positivity
    have hJ : 0 < streamJeffreysDiv (n k) (m k) ω.1 ω.2 := pos_of_mul_pos_right hω hf.le
    exact (hthresh_nonpos k ω).trans_lt hJ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds hsub
    (.of_forall fun _ ↦ measureReal_le_one)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hprob_le0

/-- Exact asymptotic Type-I rejection probability of `\eqref{RC}` for `α ∈ (0, 1 / 2)`:
under $H_0 : p = q$ (`2 ≤ r`), `(P_prod).real {ω | paperRCThreshold n m α ω.1 ω.2 <
streamJeffreysDiv n m ω.1 ω.2}` converges to
`1 - cdf (chiSquaredMeasure (r - 1)) (2 * ((gaussianReal 0 1).quantile (1 - α)) ^ 2)`.
In particular, for `r ≥ 2` and any `α ∈ (0, 1 / 2)`, this limit differs from `α` except at
coincidental roots (and for `α ∈ [1/2, 1)` it equals `1 ≠ α`). -/
theorem null_paperRCThreshold_reject_prob_tendsto
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {α : ℝ} (hα₀ : 0 < α) (hα_half : α < 1 / 2) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          paperRCThreshold (n k) (m k) α ω.1 ω.2 <
            streamJeffreysDiv (n k) (m k) ω.1 ω.2})
      l (𝓝 (1 - cdf (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ))
        (2 * ((gaussianReal 0 1).quantile (1 - α)) ^ 2))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (r - 1))
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  have hk_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let z : ℝ := (gaussianReal 0 1).quantile (1 - α)
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz_pos : 0 < z := by
    dsimp [z]
    rw [TauCeti.Probability.quantile_gaussianReal_zero_one h1α]
    have h2 : 2 * (1 - α) - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact mul_pos (Real.sqrt_pos.mpr two_pos) (Real.erfInv_pos_iff.mpr h2)
  have hstud := null_studentized_paperStat_tendstoInDistribution hr hp hn hm
    (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)))
  have hc_lim : Tendsto (fun k ↦ (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      paperStudentizedStat (n k) (m k) ω.1 ω.2 ≤ z}) l
      (𝓝 (cdf (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) (2 * z ^ 2))) := by
    have hmap_noatom : NullSingletonClass
        ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
          (fun w : ℝ ↦ √(w / 2))) := by
      let _ := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk_pos
      refine ⟨fun y ↦ ?_⟩
      rw [Measure.map_apply measurable_sqrt_div_two (measurableSet_singleton y)]
      by_cases hy0 : y = 0
      · subst hy0
        have hpre : (fun w : ℝ ↦ √(w / 2)) ⁻¹' {0} ⊆ Iic 0 := fun w hw ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Real.sqrt_eq_zero'] at hw
          exact nonpos_of_mul_nonpos_left (by linarith : w * (1 / 2) ≤ 0) (by norm_num)
        refine le_antisymm ((measure_mono hpre).trans ?_) bot_le
        have hae := TauCeti.Probability.ae_pos_chiSquaredMeasure hk_pos
        have hset : (Iic (0 : ℝ)) =ᵐ[TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)]
            (∅ : Set ℝ) := by
          filter_upwards [hae] with w hw
          simp [not_le.mpr hw]
        rw [measure_congr hset, measure_empty]
      · have hpre : (fun w : ℝ ↦ √(w / 2)) ⁻¹' {y} ⊆ {2 * y ^ 2} := fun w hw ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw ⊢
          have hsq : w / 2 = y ^ 2 := by
            have h0 : 0 ≤ w / 2 := by
              by_contra! hneg
              rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hw
              exact hy0 hw.symm
            rw [← Real.sq_sqrt h0, hw]
          linarith
        exact le_antisymm ((measure_mono hpre).trans_eq (measure_singleton _)) bot_le
    have hcont_at : ContinuousAt
        (cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
          (fun ω' : ℝ ↦ √(id ω' / 2)))) z := by
      have heq_f : (fun ω' : ℝ ↦ √(id ω' / 2)) = (fun w : ℝ ↦ √(w / 2)) := rfl
      rw [heq_f]
      let _ := hmap_noatom
      exact (Measure.continuous_cdf_of_noAtoms _).continuousAt
    have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hstud.tendsto hcont_at
    simp only [ProbabilityMeasure.coe_mk] at hcdf
    have hlim_eq : cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
        (fun ω' : ℝ ↦ √(id ω' / 2))) z =
        cdf (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) (2 * z ^ 2) := by
      have heq_f : (fun ω' : ℝ ↦ √(id ω' / 2)) = (fun w : ℝ ↦ √(w / 2)) := rfl
      rw [heq_f, Measure.cdf_map _ _ measurable_sqrt_div_two.aemeasurable z, cdf_eq_real]
      congr 1; ext w; simp only [Set.mem_Iic]
      constructor
      · intro hw
        rcases le_or_gt w 0 with hw0 | hw_pos
        · linarith [sq_nonneg z]
        · have := mul_self_le_mul_self (Real.sqrt_nonneg _) hw
          rw [Real.mul_self_sqrt (by positivity)] at this
          linarith
      · intro hw
        have h1 : √(w / 2) ≤ √(z ^ 2) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_sq hz_pos.le] at h1
    rw [hlim_eq] at hcdf
    refine hcdf.congr fun k ↦ ?_
    rw [Measure.cdf_map (P.prod P) _
      (measurable_paperStudentizedStat (n k) (m k)).aemeasurable z]
    rfl
  -- Also `P(streamPlugInSigmaHat ≤ 0) → 0` under `H_0` (`W > 0` a.s.):
  have hsig0 : Tendsto (fun k ↦ (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ 0}) l (𝓝 0) := by
    have hscaled := scaled_streamPlugInSigmaHat_tendstoInDistribution_two_mul_chiSquared hr hp hn hm
      (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)))
    let _ := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk_pos
    have hno2 : NullSingletonClass
        ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map (fun ω' ↦ 2 * id ω')) := by
      refine ⟨fun y ↦ ?_⟩
      change ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map (fun x : ℝ ↦ 2 * x))
          {y} = 0
      rw [Measure.map_apply (measurable_const_mul (2 : ℝ)) (measurableSet_singleton y)]
      have hpre : (fun x : ℝ ↦ 2 * x) ⁻¹' {y} = {y / 2} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hpre, measure_singleton]
    have hcont_at0 : ContinuousAt
        (cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
          (fun ω' ↦ 2 * id ω'))) 0 := by
      let pm2 : ProbabilityMeasure ℝ :=
        ⟨(TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map (fun ω' ↦ 2 * id ω'),
          (Measure.isProbabilityMeasure_map_iff
            (measurable_const_mul (2 : ℝ)).aemeasurable).mpr inferInstance⟩
      change ContinuousAt (cdf (pm2 : Measure ℝ)) 0
      rw [Measure.continuousAt_cdf_iff]
      exact hno2.measure_singleton 0
    have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hscaled.tendsto hcont_at0
    simp only [ProbabilityMeasure.coe_mk] at hcdf
    have h0 : cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
        (fun ω' ↦ 2 * id ω')) 0 = 0 := by
      change cdf ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).map
          (fun x : ℝ ↦ 2 * x)) 0 = 0
      rw [Measure.cdf_map _ _ (measurable_const_mul (2 : ℝ)).aemeasurable 0]
      have hpre : (fun x : ℝ ↦ 2 * x) ⁻¹' Iic 0 = Iic 0 := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hae := TauCeti.Probability.ae_pos_chiSquaredMeasure hk_pos
      have hset : (Iic (0 : ℝ)) =ᵐ[TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)]
          (∅ : Set ℝ) := by
        filter_upwards [hae] with x hx; simp [not_le.mpr hx]
      rw [hpre, measureReal_congr hset, measureReal_empty]
    rw [h0] at hcdf
    refine hcdf.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
    rw [Measure.cdf_map (P.prod P) _
      ((measurable_streamPlugInSigmaHat (n k) (m k)).const_mul _).aemeasurable 0]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    have hf : 0 < (n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) := by positivity
    constructor
    · intro h
      have : streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ 0 := by
        by_contra! hgt
        exact not_le_of_gt (mul_pos hf hgt) h
      exact this
    · intro h; exact mul_nonpos_of_nonneg_of_nonpos hf.le h
  -- Now compare `{paperRCThreshold < streamJeffreysDiv}` with `{z < paperStudentizedStat}`:
  -- On `{0 < streamPlugInSigmaHat}`, they are IDENTICAL events!
  have heq_on_pos : ∀ k, 0 < n k → 0 < m k →
      ∀ ω : (ℕ → Fin r) × (ℕ → Fin r), 0 < streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 →
        (paperRCThreshold (n k) (m k) α ω.1 ω.2 < streamJeffreysDiv (n k) (m k) ω.1 ω.2 ↔
          z < paperStudentizedStat (n k) (m k) ω.1 ω.2) := by
    intro k hnk hmk ω hsig_pos
    have ha_pos : 0 < (n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) := by positivity
    have hvar_pos : 0 < ((n k : ℝ) + (m k : ℝ)) / ((n k : ℝ) * (m k : ℝ)) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 := by positivity
    rw [paperRCThreshold_def, TauCeti.Probability.quantile_gaussianReal_eq_add_mul 0 _ h1α,
      paperStudentizedStat_def, ite_eq_left hsig_pos, zero_add]
    have hv_eq : ((Real.toNNReal (((n k : ℝ) + (m k : ℝ)) / ((n k : ℝ) * (m k : ℝ)) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) : ℝ)) =
        (((n k : ℝ) + (m k : ℝ)) / ((n k : ℝ) * (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 :=
      Real.coe_toNNReal _ hvar_pos.le
    change √(Real.toNNReal (((n k : ℝ) + (m k : ℝ)) / ((n k : ℝ) * (m k : ℝ)) *
        streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) : ℝ) * z <
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 ↔
      z < √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 / √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2)
    rw [hv_eq, Real.sqrt_mul (by positivity),
      show ((n k : ℝ) + (m k : ℝ)) / ((n k : ℝ) * (m k : ℝ)) =
        (((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ)))⁻¹ from by field_simp,
      Real.sqrt_inv]
    have hsq_a : 0 < √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) := Real.sqrt_pos.mpr ha_pos
    have hsq_s : 0 < √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) := Real.sqrt_pos.mpr hsig_pos
    rw [lt_div_iff₀ hsq_s]
    have hcross : (√((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))))⁻¹ *
        √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) * z <
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 ↔
        z * √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) <
        √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2 := by
      have hmul_eq : (√((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))))⁻¹ *
          √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2) * z =
          (√((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))))⁻¹ *
          (z * √(streamPlugInSigmaHat (n k) (m k) ω.1 ω.2)) := by ring
      rw [hmul_eq, inv_mul_lt_iff₀ hsq_a]
    exact hcross
  have hgt_lim : Tendsto (fun k ↦ (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      z < paperStudentizedStat (n k) (m k) ω.1 ω.2}) l
      (𝓝 (1 - cdf (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) (2 * z ^ 2))) := by
    have hcomp : ∀ k, (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        z < paperStudentizedStat (n k) (m k) ω.1 ω.2} =
        1 - (P.prod P).real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          paperStudentizedStat (n k) (m k) ω.1 ω.2 ≤ z} := by
      intro k
      have hm_le : MeasurableSet {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          paperStudentizedStat (n k) (m k) ω.1 ω.2 ≤ z} :=
        measurableSet_le (measurable_paperStudentizedStat (n k) (m k)) measurable_const
      have hset : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          z < paperStudentizedStat (n k) (m k) ω.1 ω.2} =
          {ω : (ℕ → Fin r) × (ℕ → Fin r) |
            paperStudentizedStat (n k) (m k) ω.1 ω.2 ≤ z}ᶜ := by
        ext ω; simp [not_le]
      rw [hset, measureReal_compl hm_le, probReal_univ]
    simp_rw [hcomp]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hc_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hgt_lim.sub hsig0)
    (by simpa using hgt_lim.add hsig0) ?_ ?_
  · filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
    have hsub : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        z < paperStudentizedStat (n k) (m k) ω.1 ω.2} ⊆
        {ω | paperRCThreshold (n k) (m k) α ω.1 ω.2 <
          streamJeffreysDiv (n k) (m k) ω.1 ω.2} ∪
        {ω | streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ 0} := by
      intro ω hω
      by_cases hsig : 0 < streamPlugInSigmaHat (n k) (m k) ω.1 ω.2
      · left; exact (heq_on_pos k hnk hmk ω hsig).mpr hω
      · right; exact not_lt.mp hsig
    have hle := (measureReal_mono hsub (measure_ne_top (P.prod P) _)).trans
      (measureReal_union_le
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          paperRCThreshold (n k) (m k) α ω.1 ω.2 <
            streamJeffreysDiv (n k) (m k) ω.1 ω.2}
        {ω : (ℕ → Fin r) × (ℕ → Fin r) | streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ 0})
    linarith
  · filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
    have hsub : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        paperRCThreshold (n k) (m k) α ω.1 ω.2 <
          streamJeffreysDiv (n k) (m k) ω.1 ω.2} ⊆
        {ω | z < paperStudentizedStat (n k) (m k) ω.1 ω.2} ∪
        {ω | streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ 0} := by
      intro ω hω
      by_cases hsig : 0 < streamPlugInSigmaHat (n k) (m k) ω.1 ω.2
      · left; exact (heq_on_pos k hnk hmk ω hsig).mp hω
      · right; exact not_lt.mp hsig
    exact (measureReal_mono hsub (measure_ne_top (P.prod P) _)).trans
      (measureReal_union_le
        {ω : (ℕ → Fin r) × (ℕ → Fin r) | z < paperStudentizedStat (n k) (m k) ω.1 ω.2}
        {ω : (ℕ → Fin r) × (ℕ → Fin r) | streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 ≤ 0})

end NullDegeneracyDisproofs

/-! ### Section 3 Binomial-Tilt Simulation Instantiations & Fixed-Threshold Power Collapse -/

section BinomialTiltInstantiations

/-- Distinct binomial-tilt parameters `θ₁ ≠ θ₂` in `(0, 1)` produce distinct standard simplices
on `Fin r` whenever `2 ≤ r`. -/
theorem binomTiltStdSimplex_ne_of_ne {r : ℕ} (hr : 2 ≤ r) {θ₁ θ₂ : ℝ}
    (h10 : 0 < θ₁) (h11 : θ₁ < 1) (h20 : 0 < θ₂) (h21 : θ₂ < 1) (hne : θ₁ ≠ θ₂) :
    binomTiltStdSimplex (by omega : 1 ≤ r) h10 h11 ≠
      binomTiltStdSimplex (by omega : 1 ≤ r) h20 h21 := by
  intro heq
  have hwt := congrArg (fun s : Convexity.StdSimplex ℝ≥0 (Fin r) ↦ (s.weights ⟨0, by omega⟩ : ℝ))
    heq
  have hwt' : (1 - θ₁) ^ (r - 1) = (1 - θ₂) ^ (r - 1) := by
    rw [coe_weights_binomTiltStdSimplex, coe_weights_binomTiltStdSimplex,
      binomTiltWeight_def, binomTiltWeight_def] at hwt
    simpa [h10.ne', h20.ne'] using hwt
  have hne0 : r - 1 ≠ 0 := by omega
  have hinj : 1 - θ₁ = 1 - θ₂ :=
    (pow_left_inj₀ (sub_pos.mpr h11).le (sub_pos.mpr h21).le hne0).mp hwt'
  exact hne (by linarith)

/-- Concrete Section 3 null calibration witness on the binomial-tilt simulation model (`θ₁ = 1/2`):
for `2 ≤ r`, under $H_0 : \theta_1 = \theta_2 = 1/2$, the repaired $\chi^2_{r-1}$ J-divergence
test has asymptotic rejection probability `α` (`0 < α < 1`). -/
theorem binomTilt_null_chiSquared_jDivergence {r : ℕ} (hr : 2 ≤ r)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let p₀ := binomTiltStdSimplex (r := r) (by omega) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p₀).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p₀)).real
        (ProbabilityTheory.chiSquaredRejectSet ((r - 1 : ℕ) : ℝ) α
          (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2)))
      l (𝓝 α) :=
  null_chiSquared_jDivergence_reject_prob_tendsto hr
    (isPositiveSimplex_binomTiltStdSimplex (r := r) (by omega) (by norm_num) (by norm_num))
    hn hm hα₀ hα₁

/-- Concrete Section 3 alternative power witness on the binomial-tilt simulation model: for
`2 ≤ r` and `θ₂ ≠ 1/2` in `(0, 1)`, the repaired $\chi^2_{r-1}$ J-divergence test has
asymptotic power `1`. -/
theorem binomTilt_alt_chiSquared_jDivergence_power {r : ℕ} (hr : 2 ≤ r) {θ₂ : ℝ}
    (hθ₂0 : 0 < θ₂) (hθ₂1 : θ₂ < 1) (hne : θ₂ ≠ 1 / 2)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) (α : ℝ) :
    let p₀ := binomTiltStdSimplex (r := r) (by omega) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    let qθ := binomTiltStdSimplex (r := r) (by omega) hθ₂0 hθ₂1
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p₀).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure qθ)).real
        (ProbabilityTheory.chiSquaredRejectSet ((r - 1 : ℕ) : ℝ) α
          (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2)))
      l (𝓝 1) :=
  alt_chiSquared_jDivergence_power_tendsto_one
    (isPositiveSimplex_binomTiltStdSimplex (r := r) (by omega) (by norm_num) (by norm_num))
    (isPositiveSimplex_binomTiltStdSimplex (r := r) (by omega) hθ₂0 hθ₂1)
    (binomTiltStdSimplex_ne_of_ne hr (by norm_num) (by norm_num) hθ₂0 hθ₂1 hne.symm)
    hn hm α

/-- **Section 3 fixed-threshold (`IV > τ`) power collapse vs. repaired $\chi^2_{r-1}$ consistency**:
for any positive fixed threshold `τ > 0` (such as Siddiqi's `τ = 0.1` weak/medium boundary) and
any positive simplices `p ≠ q` (which forces `2 ≤ r`) whose true Jeffreys divergence satisfies
`jeffreysDivReal p q < τ` (e.g. a small binomial-tilt perturbation near `θ = 1/2`), the
fixed-threshold rule `τ < streamJeffreysDiv n m` has asymptotic power `→ 0` while the repaired
$\chi^2_{r-1}$ test has asymptotic power `→ 1`. -/
theorem fixed_threshold_power_collapse_vs_chiSquared_consistency
    {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q) {τ : ℝ} (hJ_lt : jeffreysDivReal p q < τ)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) (α : ℝ) :
    let P_prod := (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)
    Tendsto (fun k ↦ P_prod.real {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        τ < streamJeffreysDiv (n k) (m k) ω.1 ω.2}) l (𝓝 0) ∧
    Tendsto (fun k ↦ P_prod.real
        (ProbabilityTheory.chiSquaredRejectSet ((r - 1 : ℕ) : ℝ) α
          (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2)))
      l (𝓝 1) := by
  refine ⟨?_, alt_chiSquared_jDivergence_power_tendsto_one hp hq hpq hn hm α⟩
  let δ := τ - jeffreysDivReal p q
  have hδ : 0 < δ := sub_pos.mpr hJ_lt
  have hprob := streamJeffreysDiv_tendsto_prob hn hm hp hq δ hδ
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hprob
  filter_upwards with k
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hJ_nn : 0 ≤ jeffreysDivReal p q := jeffreysDivReal_nonneg hp hq
  rw [abs_of_pos (by linarith)]
  linarith

/-- Concrete `r = 2` binomial-tilt witness of Siddiqi's `τ = 0.1` power collapse: choosing
`θ₁ = 1/2` and `θ₂ = 11/20` yields `p₀ ≠ q₁` with `0 < jeffreysDivReal p₀ q₁ < 1/10`, so
`streamJeffreysDiv > 1/10` has asymptotic power `0` while the $\chi^2_1$ J-divergence test has
asymptotic power `1`. -/
theorem siddiqi_fixed_threshold_power_collapse_binomTilt
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) (α : ℝ) :
    let p₀ := binomTiltStdSimplex (r := 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    let q₁ := binomTiltStdSimplex (r := 2) (by omega) (by norm_num : (0 : ℝ) < 11 / 20)
      (by norm_num)
    let P_prod := (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p₀).prod
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q₁)
    Tendsto (fun k ↦ P_prod.real {ω : (ℕ → Fin 2) × (ℕ → Fin 2) |
        (1 / 10 : ℝ) < streamJeffreysDiv (n k) (m k) ω.1 ω.2}) l (𝓝 0) ∧
    Tendsto (fun k ↦ P_prod.real
        (ProbabilityTheory.chiSquaredRejectSet ((2 - 1 : ℕ) : ℝ) α
          (fun ω : (ℕ → Fin 2) × (ℕ → Fin 2) ↦
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2)))
      l (𝓝 1) := by
  have hp₀ := isPositiveSimplex_binomTiltStdSimplex (r := 2) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hq₁ := isPositiveSimplex_binomTiltStdSimplex (r := 2) (by omega)
    (by norm_num : (0 : ℝ) < 11 / 20) (by norm_num)
  have hne := binomTiltStdSimplex_ne_of_ne (r := 2) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 11 / 20) (by norm_num) (by norm_num)
  have hJ_lt : jeffreysDivReal
      (binomTiltStdSimplex (r := 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
      (binomTiltStdSimplex (r := 2) (by omega) (by norm_num : (0 : ℝ) < 11 / 20) (by norm_num)) <
      (1 / 10 : ℝ) := by
    rw [jeffreysDivReal_def, Fin.sum_univ_two]
    simp only [coe_weights_binomTiltStdSimplex, binomTiltWeight_def, Fin.val_zero, Fin.val_one]
    norm_num
    -- `((1/2 - 9/20) * log((1/2)/(9/20)) + (1/2 - 11/20) * log((1/2)/(11/20)))`
    -- `= (1/20) * log(11 / 9)`!
    -- Since `log x ≤ x - 1`, `log (11/9) ≤ 2/9`, so `(1/20) * (2/9) = 1/90 < 1/10`!
    have hlog1 : Real.log ((1 / 2 : ℝ) / (9 / 20)) ≤ (1 / 2 : ℝ) / (9 / 20) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hlog2 : -Real.log ((1 / 2 : ℝ) / (11 / 20)) ≤ (11 / 20 : ℝ) / (1 / 2) - 1 := by
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_sub_one_of_pos (by norm_num)
    nlinarith
  exact fixed_threshold_power_collapse_vs_chiSquared_consistency hp₀ hq₁ hne hJ_lt hn hm α

end BinomialTiltInstantiations

end Papers.arxiv_2309_13183
