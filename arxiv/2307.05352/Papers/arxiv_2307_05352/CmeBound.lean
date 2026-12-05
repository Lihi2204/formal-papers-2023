module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Baur, Benedikt Fesl, Wolfgang
   Utschick, "Leveraging Variational Autoencoders for Parameterized MMSE Estimation",
   arXiv:2307.05352 (v1), https://arxiv.org/abs/2307.05352, DOI:
   https://doi.org/10.1109/TSP.2024.3439097. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05352.CmeBoundMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# MAP-VAE Conditional Mean Approximation Bound and Bias-Variance Asymptotics

Formalization of Theorem `cor:cme_bound` (`eq:cme_bound_exp`), constant-trace and
deterministic-compression MSE-optimality specializations, and low- and high-SNR limits for
`arXiv:2307.05352v1`.

## Main declarations

- `Papers.arxiv_2307_05352.cme_mapVae_expected_dist_le`: repaired expected Euclidean distance
  bound between `P[h | mY]` and `mapVaeEstimator` with outer expectation over `y` inside the
  posterior covariance trace (`cor:cme_bound`, `eq:cme_bound_exp`).
- `Papers.arxiv_2307_05352.cme_mapVae_expected_dist_le_of_const_trace`: specialization to
  almost-everywhere constant posterior trace recovering literal `eq:cme_bound_exp`.
- `Papers.arxiv_2307_05352.cme_eq_mapVae_ae_of_deterministic_latent`: exact recovery
  `P[h | mY] =ᵐ[P] mapVaeEstimator ... ∘ y` under a deterministic compression mapping
  `z =ᵐ[P] f ∘ y` with matching encoder mean `μ_φ = f` (`subsec:convergence`).
- `Papers.arxiv_2307_05352.tendsto_snrFactorC2_atTop`,
  `Papers.arxiv_2307_05352.tendsto_snrFactorC1_nhdsGT_zero`: vanishing SNR factor limits in the
  low-SNR and high-SNR regimes (`eq:c1_c2_exp`).

## Source correspondence

- `content/model.tex`: MAP-VAE expected
  error bound, MSE-optimality under deterministic compression, and conditional bias-variance
  tradeoff limits.
- `content/app.tex` (`\label{app:cme_bound2}`, `\label{eq:summand_cor}`–`\label{eq:bound_end2}`):
  conditional Cauchy-Schwarz/Hölder estimates and posterior moment assembly.

## Formalization Notes

In `arXiv:2307.05352v1`, displays `\label{eq:cme_bound_exp}` (`content/model.tex:218-221`) and
`\label{eq:bound_end2}` (`content/app.tex:284`) omit the outer expectation over `y` inside the
square-root posterior covariance trace term `\sqrt{tr(C_{p_theta(z|y)})}`.
`cme_mapVae_expected_dist_le` proves the repaired inequality, and
`cme_mapVae_expected_dist_le_of_const_trace` recovers the literal inequality when the trace is
a.e. constant; see `CmeBoundExamples.lean` for the explicit counterexample and
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. MAP-VAE Expected Error Bound (`cor:cme_bound`) -/

/-- Expected Euclidean distance bound between the conditional mean estimator `P[h | mY]` and the
single-pass MAP-VAE estimator `mapVaeEstimator` under a conditionally Gaussian latent decoder and
isotropic complex Gaussian observation noise (`cor:cme_bound`, `eq:cme_bound_exp` repaired with the
outer expectation over `y` on the posterior covariance trace). -/
theorem cme_mapVae_expected_dist_le {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ κ} (hz : MemLp z 2 P)
    {h n y : Ω → EuclideanSpace ℂ ι} (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hy : ∀ ω, y ω = h ω + n ω)
    {ς : ℝ} (hς : 0 < ς)
    (hn : HasLaw n (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P)
    (hindep : IndepFun (fun ω ↦ (z ω, h ω)) n P)
    {f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι} {L₁ : ℝ}
    (hL₁ : ∀ a b, ‖f₁ a - f₁ b‖ ≤ L₁ * ‖a - b‖)
    {f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ} {L₂ : ℝ}
    (hL₂ : ∀ a b, ‖f₂ a - f₂ b‖ ≤ L₂ * ‖a - b‖)
    (hf₂_psd : ∀ a, (f₂ a).PosSemidef)
    (h_cg : condDistrib h z P =ᵐ[P.map z] cgDecoderKernel f₁ f₂)
    {μ_φ : EuclideanSpace ℂ ι → EuclideanSpace ℝ κ}
    (hμ_φ : MemLp (fun ω ↦ μ_φ (y ω)) 2 P) :
    ∫ ω, ‖P[h | MeasurableSpace.comap y inferInstance] ω -
        mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)‖ ∂P ≤
      (snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
          (hf₂_psd (μ_φ (y ω))).isHermitian) ς * L₁ +
        snrFactorC2 (Fintype.card ι) ς * L₂) *
      (Real.sqrt (∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P) +
        Real.sqrt (∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P)) := by
  set S_n : Matrix ι ι ℂ := (ς ^ 2 : ℂ) • 1
  have hy_meas : Measurable y := by
    rw [funext hy]
    exact hh_meas.add hn_meas
  have hf₁_cont : Continuous f₁ := continuous_of_norm_sub_le hL₁
  have hf₂_cont : Continuous f₂ := continuous_of_norm_sub_le (F := Matrix ι ι ℂ) hL₂
  have hh_mem2 : MemLp h 2 P :=
    memLp_two_signal_of_cgDecoderKernel hz hh_meas hL₁ hL₂ hf₂_psd h_cg
  have hn_iso := integral_norm_sq_complexGaussianEuclidean_isotropic hn
  have hn_mem2 : MemLp n 2 P := hn_iso.1
  have hy_mem2 : MemLp y 2 P := (hh_mem2.add hn_mem2).ae_eq
    (Filter.Eventually.of_forall fun ω ↦ (hy ω).symm)
  -- Measurable representative `z'` of `z` for intermediate `(z', y)` σ-algebra conditioning
  let z' : Ω → EuclideanSpace ℝ κ := hz.aestronglyMeasurable.mk z
  have hz'_meas : Measurable z' := hz.aestronglyMeasurable.measurable_mk
  have hz_eq : z =ᵐ[P] z' := hz.aestronglyMeasurable.ae_eq_mk
  have hz'_mem2 : MemLp z' 2 P := hz.ae_eq hz_eq
  have hmap_z : P.map z' = P.map z := Measure.map_congr hz_eq.symm
  have h_cg' : condDistrib h z' P =ᵐ[P.map z'] cgDecoderKernel f₁ f₂ := by
    have h1 : P.map (fun ω ↦ (z' ω, h ω)) = (P.map z') ⊗ₘ cgDecoderKernel f₁ f₂ := by
      have hpair : P.map (fun ω ↦ (z' ω, h ω)) = P.map (fun ω ↦ (z ω, h ω)) :=
        Measure.map_congr (hz_eq.symm.prodMk Filter.EventuallyEq.rfl)
      rw [hpair, hmap_z]
      exact (condDistrib_ae_eq_iff_measure_eq_compProd hz.aemeasurable hh_meas.aemeasurable _).mp
        h_cg
    exact condDistrib_ae_eq_of_measure_eq_compProd hz'_meas.aemeasurable hh_meas.aemeasurable h1
  have hindep' : IndepFun (fun ω ↦ (z' ω, h ω)) n P :=
    hindep.congr (hz_eq.prodMk Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl
  -- Step 1: Prove `P[h | comap (z', y)] =ᵐ[P] fun ω ↦ condLmmse f₁ f₂ 1 S_n (z' ω) (y ω)`
  let wZY : Ω → EuclideanSpace ℝ κ × EuclideanSpace ℂ ι := fun ω ↦ (z' ω, y ω)
  have hwZY_meas : Measurable wZY := hz'_meas.prodMk hy_meas
  let tFun : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun p ↦ condLmmse f₁ f₂ 1 S_n p.1 p.2
  have htFun_cont : Continuous tFun := continuous_condLmmse_one hf₁_cont hf₂_cont hf₂_psd hς
  have ht_mem2 : MemLp (fun ω ↦ tFun (z' ω, y ω)) 2 P := by
    have hf₁_z' : MemLp (fun ω ↦ f₁ (z' ω)) 2 P := by
      let K₁ := max L₁ 0
      have hdom : MemLp (fun ω ↦ ‖f₁ 0‖ + K₁ * ‖z' ω‖) 2 P :=
        (memLp_const ‖f₁ 0‖).add (hz'_mem2.norm.const_mul K₁)
      refine MemLp.of_le_mul (c := 1) hdom (hf₁_cont.measurable.comp hz'_meas).aestronglyMeasurable
        ?_
      filter_upwards with ω
      rw [one_mul, Real.norm_of_nonneg (by have : 0 ≤ K₁ := le_max_right _ _; positivity)]
      have h1 : ‖f₁ (z' ω)‖ ≤ ‖f₁ 0‖ + ‖f₁ (z' ω) - f₁ 0‖ := by
        simpa using norm_add_le (f₁ 0) (f₁ (z' ω) - f₁ 0)
      have h2 : ‖f₁ (z' ω) - f₁ 0‖ ≤ K₁ * ‖z' ω‖ := by
        simpa [sub_zero] using (hL₁ (z' ω) 0).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (norm_nonneg _))
      linarith
    have hdom : MemLp (fun ω ↦ 3 * ‖f₁ (z' ω)‖ + 2 * ‖y ω‖) 2 P :=
      (hf₁_z'.norm.const_mul 3).add (hy_mem2.norm.const_mul 2)
    refine MemLp.of_le_mul (c := 1) hdom (htFun_cont.measurable.comp hwZY_meas).aestronglyMeasurable
      ?_
    filter_upwards with ω
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact norm_condLmmse_one_le f₁ f₂ hς hf₂_psd (z' ω) (y ω)
  have hce_zy : P[h | MeasurableSpace.comap wZY inferInstance] =ᵐ[P]
      fun ω ↦ tFun (z' ω, y ω) := by
    symm
    have ht_sm : StronglyMeasurable[MeasurableSpace.comap wZY inferInstance]
        (fun ω ↦ tFun (z' ω, y ω)) :=
      htFun_cont.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
    refine ae_eq_condExp_of_forall_setIntegral_eq hwZY_meas.comap_le
      (hh_mem2.integrable one_le_two)
      (fun _ _ _ ↦ (ht_mem2.integrable one_le_two).integrableOn) ?_ ht_sm.aestronglyMeasurable
    rintro _ ⟨E, hE, rfl⟩ _
    rw [← sub_eq_zero, ← integral_sub (ht_mem2.integrable one_le_two).integrableOn
      (hh_mem2.integrable one_le_two).integrableOn, ← neg_eq_zero, ← integral_neg]
    have hneg_eq : ∀ ω, -(tFun (z' ω, y ω) - h ω) =
        h ω - condLmmse f₁ f₂ 1 S_n (z' ω) (h ω + n ω) := by
      intro ω; simp [tFun, hy ω]
    simp_rw [hneg_eq]
    let tripleMap : Ω → (EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι :=
      fun ω ↦ ((z' ω, h ω), n ω)
    have htriple_meas : Measurable tripleMap := (hz'_meas.prodMk hh_meas).prodMk hn_meas
    have htriple_law : P.map tripleMap =
        ((P.map z') ⊗ₘ cgDecoderKernel f₁ f₂).prod (complexGaussianEuclidean 0 S_n) := by
      have hind_prod := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hz'_meas.prodMk hh_meas).aemeasurable hn_meas.aemeasurable).mp hindep'
      have hzh : P.map (fun ω ↦ (z' ω, h ω)) = (P.map z') ⊗ₘ cgDecoderKernel f₁ f₂ :=
        (condDistrib_ae_eq_iff_measure_eq_compProd hz'_meas.aemeasurable
          hh_meas.aemeasurable _).mp h_cg'
      rw [hind_prod, hzh, hn.map_eq]
    let G : ((EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι) →
        EuclideanSpace ℂ ι := fun q ↦
      E.indicator (fun _ ↦ q.1.2 - condLmmse f₁ f₂ 1 S_n q.1.1 (q.1.2 + q.2))
        (q.1.1, q.1.2 + q.2)
    have hG_meas : StronglyMeasurable G := by
      have hm_set : MeasurableSet
          ((fun q : (EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι ↦
            (q.1.1, q.1.2 + q.2)) ⁻¹' E) :=
        (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)) hE
      have hm_val : StronglyMeasurable
          (fun q : (EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι ↦
            q.1.2 - condLmmse f₁ f₂ 1 S_n q.1.1 (q.1.2 + q.2)) :=
        continuous_fst.snd.stronglyMeasurable.sub
          (htFun_cont.comp (continuous_fst.fst.prodMk
            (continuous_fst.snd.add continuous_snd))).stronglyMeasurable
      exact hm_val.indicator hm_set
    have hG_comp : ∀ ω, G (tripleMap ω) =
        (wZY ⁻¹' E).indicator
          (fun ω' ↦ h ω' - condLmmse f₁ f₂ 1 S_n (z' ω') (h ω' + n ω')) ω := by
      intro ω
      by_cases hω : (z' ω, y ω) ∈ E <;>
        simp [G, tripleMap, wZY, ← hy ω, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
    rw [← integral_indicator (hwZY_meas hE)]
    simp_rw [← hG_comp]
    have hG_int_P : Integrable (fun ω ↦ G (tripleMap ω)) P := by
      simp_rw [hG_comp]
      rw [integrable_indicator_iff (hwZY_meas hE)]
      have hdiff_int := (hh_mem2.sub ht_mem2).integrable one_le_two
      have heq_fn : (fun ω ↦ h ω - condLmmse f₁ f₂ 1 S_n (z' ω) (h ω + n ω)) =
          fun ω ↦ h ω - tFun (z' ω, y ω) := by ext ω; simp [tFun, hy ω]
      rw [heq_fn]
      exact hdiff_int.integrableOn
    have hG_int_map : Integrable G
        (((P.map z') ⊗ₘ cgDecoderKernel f₁ f₂).prod (complexGaussianEuclidean 0 S_n)) := by
      rw [← htriple_law]
      exact (integrable_map_measure hG_meas.aestronglyMeasurable htriple_meas.aemeasurable).mpr
        hG_int_P
    rw [← integral_map htriple_meas.aemeasurable hG_meas.aestronglyMeasurable, htriple_law,
      integral_prod G hG_int_map]
    have hzh_int : Integrable (fun zh : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι ↦
        ∫ n₀, G (zh, n₀) ∂complexGaussianEuclidean 0 S_n)
        ((P.map z') ⊗ₘ cgDecoderKernel f₁ f₂) := hG_int_map.integral_prod_left
    have hzero_comp : ∫ p : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι,
        ∫ n₀, G (p, n₀) ∂complexGaussianEuclidean 0 S_n ∂((P.map z') ⊗ₘ cgDecoderKernel f₁ f₂) =
        ∫ z₀, ∫ h₀, ∫ n₀, G ((z₀, h₀), n₀) ∂complexGaussianEuclidean 0 S_n
          ∂cgDecoderKernel f₁ f₂ z₀ ∂(P.map z') :=
      Measure.integral_compProd hzh_int
    rw [hzero_comp]
    have hpt_z₀ : ∀ z₀ : EuclideanSpace ℝ κ,
        ∫ h₀, ∫ n₀, G ((z₀, h₀), n₀) ∂complexGaussianEuclidean 0 S_n
          ∂cgDecoderKernel f₁ f₂ z₀ = 0 := by
      intro z₀
      have hcg_z₀ : cgDecoderKernel f₁ f₂ z₀ = complexGaussianEuclidean (f₁ z₀) (f₂ z₀) :=
        cgDecoderKernel_apply hf₁_cont.measurable hf₂_cont.measurable z₀
      rw [hcg_z₀]
      let Gz : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
        fun hn₀ ↦ G ((z₀, hn₀.1), hn₀.2)
      have hGz_int : Integrable Gz
          ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n)) := by
        have hm_Gz : AEStronglyMeasurable Gz
            ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n)) := by
          have hm1 : Measurable (fun hn₀ : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦
              ((z₀, hn₀.1), hn₀.2)) :=
            (measurable_const.prodMk measurable_fst).prodMk measurable_snd
          exact (hG_meas.comp_measurable hm1).aestronglyMeasurable
        have hh₀_int : Integrable (fun hn₀ : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦ ‖hn₀.1‖)
            ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n)) := by
          have hlaw1 : HasLaw (Prod.fst : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → _)
              (complexGaussianEuclidean (f₁ z₀) (f₂ z₀))
              ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n)) :=
            ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
          have hof : HasLaw (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦ p.1.ofLp)
              (properComplexGaussianMeasure (f₁ z₀).ofLp (f₂ z₀))
              ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n)) :=
            ⟨(EuclideanSpace.equiv ι ℂ).continuous.measurable.comp_aemeasurable
              hlaw1.aemeasurable, by
              have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℂ ι → ι → ℂ) :=
                (EuclideanSpace.equiv ι ℂ).continuous.measurable
              have hm_to : Measurable (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) :=
                (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable
              have hcomp :
                  ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod
                    (complexGaussianEuclidean 0 S_n)).map
                      (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦ p.1.ofLp) =
                    (complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).map WithLp.ofLp := by
                have hm_eq : ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod
                    (complexGaussianEuclidean 0 S_n)).map
                      (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦ p.1.ofLp) =
                    (((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod
                      (complexGaussianEuclidean 0 S_n)).map Prod.fst).map WithLp.ofLp :=
                  (Measure.map_map hm_of measurable_fst).symm
                rw [hm_eq]
                exact congrArg (Measure.map WithLp.ofLp) Measure.fst_prod
              rw [hcomp, complexGaussianEuclidean_def, Measure.map_map hm_of hm_to]
              exact Measure.map_id⟩
          have hi : ∀ i : ι, Integrable (fun hn₀ : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦
              ‖hn₀.1.ofLp i - (f₁ z₀).ofLp i‖ ^ 2) _ := fun i ↦ by
            have h0 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure
              (f₁ z₀).ofLp (f₂ z₀) i
            rw [← hof.map_eq] at h0
            exact h0.comp_aemeasurable hof.aemeasurable
          have hsub2 : MemLp (fun hn₀ : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦
              hn₀.1 - f₁ z₀) 2
              ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod
                (complexGaussianEuclidean 0 S_n)) := by
            rw [memLp_two_iff_integrable_sq_norm
              (f := fun hn₀ : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦ hn₀.1 - f₁ z₀)
              (continuous_fst.sub continuous_const).aestronglyMeasurable]
            simp_rw [EuclideanSpace.norm_sq_eq]
            exact integrable_finsetSum _ fun i _ ↦ hi i
          have h1_mem2 : MemLp (Prod.fst : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → _) 2
              ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod
                (complexGaussianEuclidean 0 S_n)) := by
            have heq : (Prod.fst : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → _) =
                (fun hn₀ ↦ hn₀.1 - f₁ z₀) + (fun _ ↦ f₁ z₀) := by
              ext hn₀; simp [Pi.add_apply]
            rw [heq]
            exact hsub2.add (memLp_const (f₁ z₀))
          exact (h1_mem2.integrable one_le_two).norm
        have hn₀_int : Integrable (fun hn₀ : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦ ‖hn₀.2‖)
            ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n)) := by
          have hlaw2 : HasLaw (Prod.snd : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → _)
              (complexGaussianEuclidean 0 S_n)
              ((complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n)) :=
            ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
          exact ((integral_norm_sq_complexGaussianEuclidean_isotropic hlaw2).1.integrable
            one_le_two).norm
        refine Integrable.mono'
          (((hh₀_int.const_mul 3).add (integrable_const (3 * ‖f₁ z₀‖))).add (hn₀_int.const_mul 2))
          hm_Gz (Filter.Eventually.of_forall fun hn₀ ↦ ?_)
        dsimp [Gz, G]
        by_cases hmem : (z₀, hn₀.1 + hn₀.2) ∈ E
        · rw [Set.indicator_of_mem hmem]
          calc
            ‖hn₀.1 - condLmmse f₁ f₂ 1 S_n z₀ (hn₀.1 + hn₀.2)‖
              ≤ ‖hn₀.1‖ + ‖condLmmse f₁ f₂ 1 S_n z₀ (hn₀.1 + hn₀.2)‖ := norm_sub_le _ _
            _ ≤ ‖hn₀.1‖ + (3 * ‖f₁ z₀‖ + 2 * ‖hn₀.1 + hn₀.2‖) :=
                add_le_add_right (norm_condLmmse_one_le f₁ f₂ hς hf₂_psd z₀ _) _
            _ ≤ ‖hn₀.1‖ + (3 * ‖f₁ z₀‖ + 2 * (‖hn₀.1‖ + ‖hn₀.2‖)) := by
                gcongr; exact norm_add_le _ _
            _ = 3 * ‖hn₀.1‖ + 3 * ‖f₁ z₀‖ + 2 * ‖hn₀.2‖ := by ring
        · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
      change ∫ h₀, ∫ n₀, Gz (h₀, n₀) ∂(complexGaussianEuclidean 0 S_n)
          ∂(complexGaussianEuclidean (f₁ z₀) (f₂ z₀)) = 0
      rw [← integral_prod Gz hGz_int]
      let toLpProd : (ι → ℂ) × (ι → ℂ) → EuclideanSpace ℂ ι × EuclideanSpace ℂ ι :=
        Prod.map (WithLp.toLp 2) (WithLp.toLp 2)
      have hm_toLp : Measurable (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) :=
        (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable
      have hprod_map : ((properComplexGaussianMeasure (f₁ z₀).ofLp (f₂ z₀)).prod
          (properComplexGaussianMeasure (0 : ι → ℂ) S_n)).map toLpProd =
          (complexGaussianEuclidean (f₁ z₀) (f₂ z₀)).prod (complexGaussianEuclidean 0 S_n) := by
        rw [complexGaussianEuclidean_def, complexGaussianEuclidean_def]
        exact (Measure.map_prod_map _ _ hm_toLp hm_toLp).symm
      rw [← hprod_map, integral_map (hm_toLp.prodMap hm_toLp).aemeasurable]
      · let Bz : Set (ι → ℂ) := {v | (z₀, WithLp.toLp 2 v) ∈ E}
        have hBz : MeasurableSet Bz := (measurable_const.prodMk hm_toLp) hE
        have hzero := setIntegral_wienerResidual_eq_zero_fixed (f₁ z₀).ofLp (hf₂_psd z₀) hς hBz
        have heq_int : (fun p : (ι → ℂ) × (ι → ℂ) ↦ Gz (toLpProd p)) =
            ((fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ⁻¹' Bz).indicator
              (fun p ↦ WithLp.toLp 2 ((p.1 - (f₁ z₀).ofLp) -
                (f₂ z₀ * (f₂ z₀ + S_n)⁻¹) *ᵥ ((p.1 + p.2) - (f₁ z₀).ofLp))) := by
          ext p i
          have hmem_iff : (z₀, WithLp.toLp 2 p.1 + WithLp.toLp 2 p.2) ∈ E ↔
              p ∈ (fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ⁻¹' Bz := by
            simp [Bz]
          by_cases hp : p ∈ (fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ⁻¹' Bz
          · have hpE : (z₀, WithLp.toLp 2 p.1 + WithLp.toLp 2 p.2) ∈ E := hmem_iff.mpr hp
            dsimp [Gz, G, toLpProd]
            rw [Set.indicator_of_mem hpE, Set.indicator_of_mem hp]
            simp only [condLmmse_def, condLmmseGain_def, Matrix.conjTranspose_one, Matrix.mul_one,
              Matrix.one_mul, Matrix.one_mulVec, PiLp.sub_apply, PiLp.add_apply]
            have harg : (WithLp.toLp 2 p.1 + WithLp.toLp 2 p.2).ofLp - (f₁ z₀).ofLp =
                p.1 + p.2 - (f₁ z₀).ofLp := by
              ext k
              simp
            rw [harg]
            ring
          · have hpE : (z₀, WithLp.toLp 2 p.1 + WithLp.toLp 2 p.2) ∉ E :=
              fun h ↦ hp (hmem_iff.mp h)
            dsimp [Gz, G, toLpProd]
            rw [Set.indicator_of_notMem hpE, Set.indicator_of_notMem hp]
        have hm_pre : MeasurableSet ((fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ⁻¹' Bz) :=
          (measurable_fst.add measurable_snd) hBz
        rw [heq_int, integral_indicator hm_pre]
        apply (EuclideanSpace.equiv ι ℂ).injective
        let eTo : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.toContinuousLinearMap
        let eOf : EuclideanSpace ℂ ι →L[ℝ] (ι → ℂ) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).toContinuousLinearMap
        change (∫ p in (fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ⁻¹' Bz,
            eTo ((p.1 - (f₁ z₀).ofLp) -
              (f₂ z₀ * (f₂ z₀ + S_n)⁻¹) *ᵥ ((p.1 + p.2) - (f₁ z₀).ofLp)) ∂_).ofLp = 0
        have hint_raw : IntegrableOn
            (fun p : (ι → ℂ) × (ι → ℂ) ↦ (p.1 - (f₁ z₀).ofLp) -
              (f₂ z₀ * (f₂ z₀ + S_n)⁻¹) *ᵥ ((p.1 + p.2) - (f₁ z₀).ofLp))
            ((fun p ↦ p.1 + p.2) ⁻¹' Bz)
            ((properComplexGaussianMeasure (f₁ z₀).ofLp (f₂ z₀)).prod
              (properComplexGaussianMeasure (0 : ι → ℂ) S_n)) := by
          have hback : Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ Gz (toLpProd p))
              ((properComplexGaussianMeasure (f₁ z₀).ofLp (f₂ z₀)).prod
                (properComplexGaussianMeasure (0 : ι → ℂ) S_n)) := by
            refine (integrable_map_measure
              (μ := (properComplexGaussianMeasure (f₁ z₀).ofLp (f₂ z₀)).prod
                (properComplexGaussianMeasure (0 : ι → ℂ) S_n))
              (f := toLpProd) (g := Gz) ?_ (hm_toLp.prodMap hm_toLp).aemeasurable).mp ?_
            · rw [hprod_map]; exact hGz_int.aestronglyMeasurable
            · rwa [hprod_map]
          rw [heq_int, integrable_indicator_iff hm_pre] at hback
          exact (eOf.integrable_comp hback).congr (ae_of_all _ fun p ↦ rfl)
        rw [eTo.integral_comp_comm hint_raw]
        have hzero' : ∫ p in (fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ⁻¹' Bz,
            (p.1 - (f₁ z₀).ofLp) -
              (f₂ z₀ * (f₂ z₀ + S_n)⁻¹) *ᵥ ((p.1 + p.2) - (f₁ z₀).ofLp)
            ∂((properComplexGaussianMeasure (f₁ z₀).ofLp (f₂ z₀)).prod
              (properComplexGaussianMeasure (0 : ι → ℂ) S_n)) = 0 := hzero
        rw [hzero']
        rfl
      · rw [hprod_map]
        exact hGz_int.aestronglyMeasurable
    exact integral_eq_zero_of_ae (ae_of_all (P.map z') hpt_z₀)
  -- Step 2: Tower `P[h | mY] =ᵐ[P] fun ω ↦ ∫ z₀, tFun (z₀, y ω) ∂(condDistrib z y P (y ω))`
  have hmY_le_ZY : MeasurableSpace.comap y inferInstance ≤
      MeasurableSpace.comap wZY inferInstance := by
    have hy_comp : y = Prod.snd ∘ wZY := rfl
    rw [hy_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have ht_z_ae : (fun ω ↦ tFun (z' ω, y ω)) =ᵐ[P] fun ω ↦ tFun (z ω, y ω) := by
    filter_upwards [hz_eq] with ω hω
    rw [hω]
  have ht_z_mem2 : MemLp (fun ω ↦ tFun (z ω, y ω)) 2 P := ht_mem2.ae_eq ht_z_ae
  have hcme_ae : P[h | MeasurableSpace.comap y inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z₀, tFun (z₀, y ω) ∂(condDistrib z y P (y ω)) := by
    have htower : P[h | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        P[P[h | MeasurableSpace.comap wZY inferInstance] |
          MeasurableSpace.comap y inferInstance] :=
      (condExp_condExp_of_le hmY_le_ZY hwZY_meas.comap_le).symm
    have hcongr : P[P[h | MeasurableSpace.comap wZY inferInstance] |
          MeasurableSpace.comap y inferInstance] =ᵐ[P]
        P[fun ω ↦ tFun (z ω, y ω) | MeasurableSpace.comap y inferInstance] :=
      condExp_congr_ae (hce_zy.trans ht_z_ae)
    have hdis := condExp_prod_ae_eq_integral_condDistrib hy_meas hz.aemeasurable
      (f := fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦ tFun (p.2, p.1))
      (htFun_cont.comp (continuous_snd.prodMk continuous_fst)).stronglyMeasurable
      (ht_z_mem2.integrable one_le_two)
    exact (htower.trans hcongr).trans hdis
  -- Step 3: Handle empty vs nonempty `κ`
  by_cases hκ : Nonempty κ
  · classical
    obtain ⟨k₀⟩ := hκ
    have hL₁_nn : 0 ≤ L₁ := by
      let e₀ : EuclideanSpace ℝ κ := PiLp.single 2 k₀ 1
      have he₀ : ‖e₀ - 0‖ = 1 := by simp [e₀]
      have h0 := hL₁ e₀ 0
      rw [he₀, mul_one] at h0
      exact (norm_nonneg _).trans h0
    have hL₂_nn : 0 ≤ L₂ := by
      let e₀ : EuclideanSpace ℝ κ := PiLp.single 2 k₀ 1
      have he₀ : ‖e₀ - 0‖ = 1 := by simp [e₀]
      have h0 := hL₂ e₀ 0
      rw [he₀, mul_one] at h0
      exact (norm_nonneg _).trans h0
    -- Residual `gN (z₀, y₀) = y₀ - tFun (z₀, y₀)` satisfies `gN (z ω, y ω) =ᵐ[P] P[n | wZY]`
    let gN : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
      fun p ↦ p.2 - tFun p
    have hgN_cont : Continuous gN := continuous_snd.sub htFun_cont
    have hgN_ae_condExp : (fun ω ↦ gN (z ω, y ω)) =ᵐ[P]
        P[n | MeasurableSpace.comap wZY inferInstance] := by
      have hy_ce : P[y | MeasurableSpace.comap wZY inferInstance] = y :=
        condExp_of_stronglyMeasurable hwZY_meas.comap_le
          (stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le hmY_le_ZY))
          (hy_mem2.integrable one_le_two)
      have hn_eq : n = y - h := by ext ω; simp [hy ω]
      have hsub := condExp_sub (hy_mem2.integrable one_le_two) (hh_mem2.integrable one_le_two)
        (MeasurableSpace.comap wZY inferInstance)
      filter_upwards [hsub, hce_zy, ht_z_ae] with ω hω_sub hω_ce hω_tz
      dsimp [gN]
      rw [← hω_tz, ← hω_ce, hn_eq]
      have hpt := hω_sub.symm
      simp only [Pi.sub_apply, hy_ce] at hpt
      exact hpt
    have hgN_mem2 : MemLp (fun ω ↦ gN (z ω, y ω)) 2 P :=
      (hn_mem2.condExp one_le_two).ae_eq hgN_ae_condExp.symm
    have hgN_l2_le : ∫ ω, ‖gN (z ω, y ω)‖ ^ 2 ∂P ≤ (Fintype.card ι : ℝ) * ς ^ 2 := by
      have heq : ∫ ω, ‖gN (z ω, y ω)‖ ^ 2 ∂P =
          ∫ ω, ‖P[n | MeasurableSpace.comap wZY inferInstance] ω‖ ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hgN_ae_condExp] with ω hω; rw [hω]
      rw [heq, ← hn_iso.2]
      have heLp := eLpNorm_condExp_le_eLpNorm (μ := P)
        (m := MeasurableSpace.comap wZY inferInstance) n (p := 2) one_le_two
      have hpow : eLpNorm (P[n | MeasurableSpace.comap wZY inferInstance]) 2 P ^ (2 : ℝ) ≤
          eLpNorm n 2 P ^ (2 : ℝ) := ENNReal.rpow_le_rpow heLp (by positivity)
      have hto : ∀ {v : Ω → EuclideanSpace ℂ ι} (hv : MemLp v 2 P),
          (eLpNorm v 2 P ^ (2 : ℝ)).toReal = ∫ ω, ‖v ω‖ ^ 2 ∂P := by
        intro v hv
        have hints : 0 ≤ ∫ ω, ‖v ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hv]
        simp only [ENNReal.toReal_ofNat]
        have hsq : ∀ ω, ‖v ω‖ ^ (2 : ℝ) = ‖v ω‖ ^ (2 : ℕ) := fun ω ↦ Real.rpow_two _
        simp_rw [hsq]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.rpow_nonneg hints _),
          ← Real.rpow_natCast, ← Real.rpow_mul hints]
        norm_num
      have hfin : eLpNorm n 2 P ^ (2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hn_mem2.eLpNorm_ne_top
      have hmono := ENNReal.toReal_mono hfin hpow
      rwa [hto (hn_mem2.condExp one_le_two), hto hn_mem2] at hmono
    have hz_sq_map : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦ ‖p.2‖ ^ 2)
        (P.map fun ω ↦ (y ω, z ω)) :=
      (integrable_map_measure ((continuous_norm.pow 2).comp continuous_snd).aestronglyMeasurable
        (hy_meas.aemeasurable.prodMk hz.aemeasurable)).mpr (hz.integrable_norm_pow two_ne_zero)
    have hz_id_map : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦ p.2)
        (P.map fun ω ↦ (y ω, z ω)) :=
      (integrable_map_measure continuous_snd.aestronglyMeasurable
        (hy_meas.aemeasurable.prodMk hz.aemeasurable)).mpr (hz.integrable one_le_two)
    have ht_map : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦ tFun (p.2, p.1))
        (P.map fun ω ↦ (y ω, z ω)) :=
      (integrable_map_measure
        (htFun_cont.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable
        (hy_meas.aemeasurable.prodMk hz.aemeasurable)).mpr (ht_z_mem2.integrable one_le_two)
    have hgN_map : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦
        ‖gN (p.2, p.1)‖ ^ 2) (P.map fun ω ↦ (y ω, z ω)) :=
      (integrable_map_measure
        ((hgN_cont.norm.pow 2).comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable
        (hy_meas.aemeasurable.prodMk hz.aemeasurable)).mpr
        (hgN_mem2.integrable_norm_pow two_ne_zero)
    have hae_z_sq : ∀ᵐ ω ∂P, Integrable (fun z₀ ↦ ‖z₀‖ ^ 2) (condDistrib z y P (y ω)) :=
      hz_sq_map.condDistrib_ae hy_meas.aemeasurable hz.aemeasurable
    have hae_z_id : ∀ᵐ ω ∂P, Integrable (fun z₀ ↦ z₀) (condDistrib z y P (y ω)) :=
      hz_id_map.condDistrib_ae hy_meas.aemeasurable hz.aemeasurable
    have hae_t : ∀ᵐ ω ∂P, Integrable (fun z₀ ↦ tFun (z₀, y ω)) (condDistrib z y P (y ω)) :=
      ht_map.condDistrib_ae hy_meas.aemeasurable hz.aemeasurable
    have hae_gN : ∀ᵐ ω ∂P, Integrable (fun z₀ ↦ ‖gN (z₀, y ω)‖ ^ 2) (condDistrib z y P (y ω)) :=
      hgN_map.condDistrib_ae hy_meas.aemeasurable hz.aemeasurable
    let Q : Ω → ℝ := fun ω ↦
      (posteriorLatentCov z y P (y ω)).trace + ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2
    let R : Ω → ℝ := fun ω ↦ ∫ z₀, ‖gN (z₀, y ω)‖ ^ 2 ∂(condDistrib z y P (y ω))
    have hQ_ae_eq : ∀ᵐ ω ∂P, Q ω = ∫ z₀, ‖z₀ - μ_φ (y ω)‖ ^ 2 ∂(condDistrib z y P (y ω)) := by
      filter_upwards [hae_z_sq] with ω hsq
      have hκ_prob : IsProbabilityMeasure (condDistrib z y P (y ω)) := inferInstance
      have hz₀_memLp :
          MemLp (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) 2 (condDistrib z y P (y ω)) :=
        (memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable).mpr hsq
      have hid := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        (condDistrib z y P (y ω)) hz₀_memLp (μ_φ (y ω))
      rw [← posteriorLatentMean_def, ← posteriorLatentCov_def] at hid
      dsimp [Q]
      linarith
    have hm_lp : MemLp (fun ω ↦ posteriorLatentMean z y P (y ω)) 2 P :=
      (hz.condExp one_le_two).ae_eq (posteriorLatentMean_ae_eq_condExp hz hy_meas).symm
    have htr_info := integral_trace_posteriorLatentCov_eq hz hy_meas
    have hdiff_int : Integrable (fun ω ↦ ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2) P :=
      (hm_lp.sub hμ_φ).integrable_norm_pow two_ne_zero
    have hQ_int : Integrable Q P := htr_info.1.add hdiff_int
    have hQ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Q ω := by
      filter_upwards [hQ_ae_eq] with ω hω
      rw [hω]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have hQ_int_eq : ∫ ω, Q ω ∂P =
        ∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P +
          ∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P :=
      integral_add htr_info.1 hdiff_int
    have hR_int : Integrable R P :=
      hgN_map.integral_condDistrib hy_meas.aemeasurable hz.aemeasurable
    have hR_int_eq : ∫ ω, R ω ∂P = ∫ ω, ‖gN (z ω, y ω)‖ ^ 2 ∂P := by
      have hdis := condExp_prod_ae_eq_integral_condDistrib hy_meas hz.aemeasurable
        (f := fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦ ‖gN (p.2, p.1)‖ ^ 2)
        ((hgN_cont.norm.pow 2).comp (continuous_snd.prodMk continuous_fst)).stronglyMeasurable
        (hgN_mem2.integrable_norm_pow two_ne_zero)
      rw [← integral_congr_ae hdis]
      exact integral_condExp hy_meas.comap_le
    -- Pointwise fiber bound for `P`-a.e. `ω`
    let c₁ : Ω → ℝ := fun ω ↦ ς ^ 2 / (smallestEigenvalue (f₂ (μ_φ (y ω)))
      (hf₂_psd (μ_φ (y ω))).isHermitian + ς ^ 2)
    have hpt_ae : ∀ᵐ ω ∂P,
        ‖P[h | MeasurableSpace.comap y inferInstance] ω -
            mapVaeEstimator f₁ f₂ μ_φ 1 S_n (y ω)‖ ≤
          L₁ * (c₁ ω * Real.sqrt (Q ω)) +
            (L₂ / ς ^ 2) * (Real.sqrt (Q ω) * Real.sqrt (R ω)) := by
      filter_upwards [hcme_ae, hae_t, hae_z_sq, hae_z_id, hae_gN, hQ_ae_eq] with
          ω hω_cme hω_t hω_sq hω_id hω_gN hω_Q
      let κy := condDistrib z y P (y ω)
      have hκ_prob : IsProbabilityMeasure κy := inferInstance
      let u₀ := μ_φ (y ω)
      let y₀ := y ω
      have hsub_eq : P[h | MeasurableSpace.comap y inferInstance] ω -
          mapVaeEstimator f₁ f₂ μ_φ 1 S_n y₀ =
          ∫ z₀, (tFun (z₀, y₀) - tFun (u₀, y₀)) ∂κy := by
        rw [hω_cme, mapVaeEstimator_def]
        have hconst : tFun (u₀, y₀) = ∫ _z₀, tFun (u₀, y₀) ∂κy := by
          rw [integral_const, probReal_univ, one_smul]
        change (∫ z₀, tFun (z₀, y₀) ∂κy) - tFun (u₀, y₀) =
          ∫ z₀, (tFun (z₀, y₀) - tFun (u₀, y₀)) ∂κy
        conv_lhs => rw [hconst]
        rw [← integral_sub hω_t (integrable_const _)]
      rw [hsub_eq]
      have hnorm_le_int : ‖∫ z₀, (tFun (z₀, y₀) - tFun (u₀, y₀)) ∂κy‖ ≤
          ∫ z₀, ‖tFun (z₀, y₀) - tFun (u₀, y₀)‖ ∂κy := norm_integral_le_integral_norm _
      have hdiff_mem2 : MemLp (fun z₀ ↦ ‖z₀ - u₀‖) 2 κy := by
        have hz₀_mem2 : MemLp (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) 2 κy :=
          (memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable).mpr hω_sq
        exact (hz₀_mem2.sub (memLp_const u₀)).norm
      have hgN_mem2' : MemLp (fun z₀ ↦ ‖gN (z₀, y₀)‖) 2 κy := by
        have hm : Measurable (fun z₀ ↦ ‖gN (z₀, y₀)‖) :=
          (hgN_cont.norm.comp (continuous_id.prodMk continuous_const)).measurable
        rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hω_gN
      have hterm1_mem : Integrable (fun z₀ ↦ c₁ ω * L₁ * ‖z₀ - u₀‖) κy :=
        ((hdiff_mem2.integrable one_le_two).const_mul _)
      have hterm2_mem : Integrable (fun z₀ ↦ (L₂ / ς ^ 2) * (‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖)) κy :=
        (hdiff_mem2.integrable_mul hgN_mem2').const_mul _
      have hpt_z₀ : ∀ z₀, ‖tFun (z₀, y₀) - tFun (u₀, y₀)‖ ≤
          c₁ ω * L₁ * ‖z₀ - u₀‖ + (L₂ / ς ^ 2) * (‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖) := by
        intro z₀
        have hid := condLmmse_sub_mapVaeEstimator_eq f₁ f₂ μ_φ hς hf₂_psd z₀ y₀
        dsimp only at hid
        have hres := residual_condLmmse_eq f₁ f₂ μ_φ hς hf₂_psd z₀ y₀
        dsimp only at hres
        set Γ : Matrix ι ι ℂ := f₂ u₀ + (ς ^ 2 : ℂ) • 1
        set Ψ : Matrix ι ι ℂ := f₂ z₀ - f₂ u₀
        have hsplit : tFun (z₀, y₀) - tFun (u₀, y₀) =
            WithLp.toLp 2 ((1 - Γ⁻¹ * f₂ u₀) *ᵥ ((f₁ z₀).ofLp - (f₁ u₀).ofLp)) +
              WithLp.toLp 2 ((Γ⁻¹ * Ψ) *ᵥ (gN (z₀, y₀)).ofLp) := by
          have hsub : tFun (z₀, y₀) - tFun (u₀, y₀) =
              condLmmse f₁ f₂ 1 S_n z₀ y₀ - mapVaeEstimator f₁ f₂ μ_φ 1 S_n y₀ := by
            simp [tFun, mapVaeEstimator_def, u₀, y₀]
          rw [hsub, hid]
          apply (EuclideanSpace.equiv ι ℂ).injective
          have hres_ofLp : ((1 : Matrix ι ι ℂ) - (Γ + Ψ)⁻¹ * f₂ z₀) *ᵥ (y₀.ofLp - (f₁ z₀).ofLp) =
              (gN (z₀, y₀)).ofLp := by
            have h1 := congrArg WithLp.ofLp hres
            simpa [gN, tFun] using h1
          have hmv_assoc :
              (Γ⁻¹ * Ψ * ((1 : Matrix ι ι ℂ) - (Γ + Ψ)⁻¹ * f₂ z₀)) *ᵥ (y₀.ofLp - (f₁ z₀).ofLp) =
              (Γ⁻¹ * Ψ) *ᵥ (gN (z₀, y₀)).ofLp := by
            rw [← Matrix.mulVec_mulVec (y₀.ofLp - (f₁ z₀).ofLp) (Γ⁻¹ * Ψ)
                ((1 : Matrix ι ι ℂ) - (Γ + Ψ)⁻¹ * f₂ z₀), hres_ofLp]
          ext i
          have hadd_i : (((1 : Matrix ι ι ℂ) - Γ⁻¹ * f₂ u₀) *ᵥ ((f₁ z₀).ofLp - (f₁ u₀).ofLp) +
              (Γ⁻¹ * Ψ * ((1 : Matrix ι ι ℂ) - (Γ + Ψ)⁻¹ * f₂ z₀)) *ᵥ
                (y₀.ofLp - (f₁ z₀).ofLp)) i =
            (((1 : Matrix ι ι ℂ) - Γ⁻¹ * f₂ u₀) *ᵥ ((f₁ z₀).ofLp - (f₁ u₀).ofLp)) i +
              ((Γ⁻¹ * Ψ) *ᵥ (gN (z₀, y₀)).ofLp) i := by
            rw [Pi.add_apply, hmv_assoc]
          exact hadd_i
        rw [hsplit]
        have hnorm1 : ‖WithLp.toLp 2 ((1 - Γ⁻¹ * f₂ u₀) *ᵥ ((f₁ z₀).ofLp - (f₁ u₀).ofLp))‖ ≤
            c₁ ω * L₁ * ‖z₀ - u₀‖ := by
          have hm1 := Matrix.l2_opNorm_mulVec (1 - Γ⁻¹ * f₂ u₀) (f₁ z₀ - f₁ u₀)
          have hnorm_mat : ‖(1 : Matrix ι ι ℂ) - Γ⁻¹ * f₂ u₀‖ = c₁ ω :=
            l2_opNorm_one_sub_gamma_inv_mul (hf₂_psd u₀) hς
          change ‖WithLp.toLp 2 ((1 - Γ⁻¹ * f₂ u₀) *ᵥ (f₁ z₀ - f₁ u₀).ofLp)‖ ≤ _ at hm1
          rw [WithLp.ofLp_sub, hnorm_mat] at hm1
          have hc1_nn : 0 ≤ c₁ ω := by
            have hξ := smallestEigenvalue_nonneg (hf₂_psd u₀)
            dsimp [c₁]; positivity
          calc
            ‖WithLp.toLp 2 ((1 - Γ⁻¹ * f₂ u₀) *ᵥ ((f₁ z₀).ofLp - (f₁ u₀).ofLp))‖
              ≤ c₁ ω * ‖f₁ z₀ - f₁ u₀‖ := hm1
            _ ≤ c₁ ω * (L₁ * ‖z₀ - u₀‖) := mul_le_mul_of_nonneg_left (hL₁ z₀ u₀) hc1_nn
            _ = c₁ ω * L₁ * ‖z₀ - u₀‖ := by ring
        have hnorm2 : ‖WithLp.toLp 2 ((Γ⁻¹ * Ψ) *ᵥ (gN (z₀, y₀)).ofLp)‖ ≤
            (L₂ / ς ^ 2) * (‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖) := by
          have hm2 := Matrix.l2_opNorm_mulVec (Γ⁻¹ * Ψ) (gN (z₀, y₀))
          change ‖WithLp.toLp 2 ((Γ⁻¹ * Ψ) *ᵥ (gN (z₀, y₀)).ofLp)‖ ≤ _ at hm2
          have hΓ_le : ‖Γ⁻¹‖ ≤ 1 / ς ^ 2 := l2_opNorm_gamma_inv_le (hf₂_psd u₀) hς
          have hΨ_le : ‖Ψ‖ ≤ L₂ * ‖z₀ - u₀‖ := hL₂ z₀ u₀
          have hmul : ‖Γ⁻¹ * Ψ‖ ≤ (1 / ς ^ 2) * (L₂ * ‖z₀ - u₀‖) :=
            (norm_mul_le Γ⁻¹ Ψ).trans (mul_le_mul hΓ_le hΨ_le (norm_nonneg _) (by positivity))
          calc
            ‖WithLp.toLp 2 ((Γ⁻¹ * Ψ) *ᵥ (gN (z₀, y₀)).ofLp)‖
              ≤ ‖Γ⁻¹ * Ψ‖ * ‖gN (z₀, y₀)‖ := hm2
            _ ≤ ((1 / ς ^ 2) * (L₂ * ‖z₀ - u₀‖)) * ‖gN (z₀, y₀)‖ :=
                mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
            _ = (L₂ / ς ^ 2) * (‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖) := by ring
        exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
      have hint_sub_int : Integrable (fun z₀ ↦ ‖tFun (z₀, y₀) - tFun (u₀, y₀)‖) κy :=
        (hω_t.sub (integrable_const _)).norm
      have hint_le : ∫ z₀, ‖tFun (z₀, y₀) - tFun (u₀, y₀)‖ ∂κy ≤
          c₁ ω * L₁ * (∫ z₀, ‖z₀ - u₀‖ ∂κy) +
            (L₂ / ς ^ 2) * ∫ z₀, ‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖ ∂κy := by
        have h1 := integral_mono hint_sub_int (hterm1_mem.add hterm2_mem) hpt_z₀
        change ∫ z₀, ‖tFun (z₀, y₀) - tFun (u₀, y₀)‖ ∂κy ≤
          ∫ z₀, (c₁ ω * L₁ * ‖z₀ - u₀‖ + (L₂ / ς ^ 2) * (‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖)) ∂κy at h1
        rw [integral_add hterm1_mem hterm2_mem, integral_const_mul, integral_const_mul] at h1
        exact h1
      have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      have hcs1 : ∫ z₀, ‖z₀ - u₀‖ ∂κy ≤ Real.sqrt (Q ω) := by
        have hm1 : ∫ z₀, (1 : ℝ) * ‖z₀ - u₀‖ ∂κy ≤
            (∫ z₀, (1 : ℝ) ^ (2 : ℝ) ∂κy) ^ (1 / (2 : ℝ)) *
              (∫ z₀, ‖z₀ - u₀‖ ^ (2 : ℝ) ∂κy) ^ (1 / (2 : ℝ)) :=
          integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (memLp_const 1) (by simpa using hdiff_mem2)
        simp only [one_mul, integral_const, probReal_univ, one_smul, Real.rpow_two,
          ← Real.sqrt_eq_rpow, one_pow, Real.sqrt_one] at hm1
        change ∫ z₀, ‖z₀ - u₀‖ ∂κy ≤ Real.sqrt (∫ z₀, ‖z₀ - u₀‖ ^ 2 ∂κy) at hm1
        rwa [hω_Q]
      have hcs2 : ∫ z₀, ‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖ ∂κy ≤ Real.sqrt (Q ω) * Real.sqrt (R ω) := by
        have hm2 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (by simpa using hdiff_mem2) (by simpa using hgN_mem2')
        simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hm2
        change ∫ z₀, ‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖ ∂κy ≤
          Real.sqrt (∫ z₀, ‖z₀ - u₀‖ ^ 2 ∂κy) * Real.sqrt (∫ z₀, ‖gN (z₀, y₀)‖ ^ 2 ∂κy) at hm2
        rwa [hω_Q]
      have hc1_nn : 0 ≤ c₁ ω := by
        have hξ := smallestEigenvalue_nonneg (hf₂_psd u₀)
        dsimp [c₁]; positivity
      calc
        ‖∫ z₀, (tFun (z₀, y₀) - tFun (u₀, y₀)) ∂κy‖
          ≤ ∫ z₀, ‖tFun (z₀, y₀) - tFun (u₀, y₀)‖ ∂κy := hnorm_le_int
        _ ≤ c₁ ω * L₁ * (∫ z₀, ‖z₀ - u₀‖ ∂κy) +
              (L₂ / ς ^ 2) * ∫ z₀, ‖z₀ - u₀‖ * ‖gN (z₀, y₀)‖ ∂κy := hint_le
        _ ≤ c₁ ω * L₁ * Real.sqrt (Q ω) + (L₂ / ς ^ 2) * (Real.sqrt (Q ω) * Real.sqrt (R ω)) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs1 (mul_nonneg hc1_nn hL₁_nn))
              (mul_le_mul_of_nonneg_left hcs2 (by positivity))
        _ = L₁ * (c₁ ω * Real.sqrt (Q ω)) +
              (L₂ / ς ^ 2) * (Real.sqrt (Q ω) * Real.sqrt (R ω)) := by ring
    -- Outer `L²` Cauchy-Schwarz / Hölder step
    have hmap_mem2 : MemLp (fun ω ↦ mapVaeEstimator f₁ f₂ μ_φ 1 S_n (y ω)) 2 P := by
      have hf₁_mu : MemLp (fun ω ↦ f₁ (μ_φ (y ω))) 2 P := by
        let K₁ := max L₁ 0
        have hdom : MemLp (fun ω ↦ ‖f₁ 0‖ + K₁ * ‖μ_φ (y ω)‖) 2 P :=
          (memLp_const ‖f₁ 0‖).add (hμ_φ.norm.const_mul K₁)
        refine MemLp.of_le_mul (c := 1) hdom
          (hf₁_cont.comp_aestronglyMeasurable hμ_φ.aestronglyMeasurable) ?_
        filter_upwards with ω
        rw [one_mul, Real.norm_of_nonneg (by have : 0 ≤ K₁ := le_max_right _ _; positivity)]
        have h1 : ‖f₁ (μ_φ (y ω))‖ ≤ ‖f₁ 0‖ + ‖f₁ (μ_φ (y ω)) - f₁ 0‖ := by
          simpa using norm_add_le (f₁ 0) (f₁ (μ_φ (y ω)) - f₁ 0)
        have h2 : ‖f₁ (μ_φ (y ω)) - f₁ 0‖ ≤ K₁ * ‖μ_φ (y ω)‖ := by
          simpa [sub_zero] using (hL₁ (μ_φ (y ω)) 0).trans
            (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (norm_nonneg _))
        linarith
      have hdom : MemLp (fun ω ↦ 3 * ‖f₁ (μ_φ (y ω))‖ + 2 * ‖y ω‖) 2 P :=
        (hf₁_mu.norm.const_mul 3).add (hy_mem2.norm.const_mul 2)
      have heq_map : (fun ω ↦ mapVaeEstimator f₁ f₂ μ_φ 1 S_n (y ω)) =
          fun ω ↦ tFun (μ_φ (y ω), y ω) := by
        ext ω; simp [mapVaeEstimator_def, tFun]
      rw [heq_map]
      refine MemLp.of_le_mul (c := 1) hdom
        (htFun_cont.comp_aestronglyMeasurable
          (hμ_φ.aestronglyMeasurable.prodMk hy_mem2.aestronglyMeasurable)) ?_
      filter_upwards with ω
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact norm_condLmmse_one_le f₁ f₂ hς hf₂_psd (μ_φ (y ω)) (y ω)
    have hlhs_int : Integrable (fun ω ↦
        ‖P[h | MeasurableSpace.comap y inferInstance] ω -
          mapVaeEstimator f₁ f₂ μ_φ 1 S_n (y ω)‖) P :=
      ((integrable_condExp (m := MeasurableSpace.comap y inferInstance) (μ := P) (f := h)).sub
        (hmap_mem2.integrable one_le_two)).norm
    have hsqrtQ_mem2 : MemLp (fun ω ↦ Real.sqrt (Q ω)) 2 P := by
      have hasm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (Q ω)) P :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hQ_int.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hasm]
      refine hQ_int.congr ?_
      filter_upwards [hQ_nonneg] with ω hω
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hω]
    have hsqrtR_mem2 : MemLp (fun ω ↦ Real.sqrt (R ω)) 2 P := by
      have hasm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (R ω)) P :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hR_int.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hasm]
      refine hR_int.congr ?_
      filter_upwards with ω
      have hR_nn : 0 ≤ R ω := integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hR_nn]
    have hc1_mem2 : MemLp c₁ 2 P := by
      let ξCont : EuclideanSpace ℝ κ → ℝ := fun u ↦
        smallestEigenvalue (hermitianPart (f₂ u)) (isHermitian_hermitianPart (f₂ u))
      have hξCont : Continuous ξCont := continuous_smallestEigenvalue_hermitianPart.comp hf₂_cont
      let gCont : EuclideanSpace ℝ κ → ℝ := fun u ↦ ς ^ 2 / (max 0 (ξCont u) + ς ^ 2)
      have hgCont : Continuous gCont := by
        refine continuous_const.div ((continuous_const.max hξCont).add continuous_const) fun u ↦ ?_
        have hnn : 0 ≤ max (0 : ℝ) (ξCont u) := le_max_left _ _
        positivity
      have hc1_eq : c₁ = fun ω ↦ gCont (μ_φ (y ω)) := by
        ext ω
        have hξ_nn : 0 ≤ smallestEigenvalue (f₂ (μ_φ (y ω))) (hf₂_psd (μ_φ (y ω))).isHermitian :=
          smallestEigenvalue_nonneg (hf₂_psd (μ_φ (y ω)))
        have hξ_eq : ξCont (μ_φ (y ω)) =
            smallestEigenvalue (f₂ (μ_φ (y ω))) (hf₂_psd (μ_φ (y ω))).isHermitian := by
          dsimp [ξCont]
          rw [smallestEigenvalue_def, smallestEigenvalue_def]
          congr 1
          exact hermitianPart_eq_self (hf₂_psd (μ_φ (y ω))).isHermitian
        dsimp [c₁, gCont]
        rw [hξ_eq, max_eq_right hξ_nn]
      have hc1_asm : AEStronglyMeasurable c₁ P := by
        rw [hc1_eq]
        exact hgCont.comp_aestronglyMeasurable hμ_φ.aestronglyMeasurable
      refine MemLp.of_bound hc1_asm 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hξ_nn : 0 ≤ smallestEigenvalue (f₂ (μ_φ (y ω))) (hf₂_psd (μ_φ (y ω))).isHermitian :=
        smallestEigenvalue_nonneg (hf₂_psd (μ_φ (y ω)))
      have hc1_nn : 0 ≤ c₁ ω := by dsimp [c₁]; positivity
      have hc1_le : c₁ ω ≤ 1 := by
        dsimp [c₁]
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left hξ_nn
      rwa [Real.norm_of_nonneg hc1_nn]
    have hrhs1_int : Integrable (fun ω ↦ L₁ * (c₁ ω * Real.sqrt (Q ω))) P :=
      (hc1_mem2.integrable_mul hsqrtQ_mem2).const_mul L₁
    have hrhs2_int : Integrable (fun ω ↦ (L₂ / ς ^ 2) * (Real.sqrt (Q ω) * Real.sqrt (R ω))) P :=
      (hsqrtQ_mem2.integrable_mul hsqrtR_mem2).const_mul (L₂ / ς ^ 2)
    have houter_le : ∫ ω, ‖P[h | MeasurableSpace.comap y inferInstance] ω -
        mapVaeEstimator f₁ f₂ μ_φ 1 S_n (y ω)‖ ∂P ≤
        L₁ * (∫ ω, c₁ ω * Real.sqrt (Q ω) ∂P) +
          (L₂ / ς ^ 2) * (∫ ω, Real.sqrt (Q ω) * Real.sqrt (R ω) ∂P) := by
      have hm := integral_mono_ae hlhs_int (hrhs1_int.add hrhs2_int) hpt_ae
      change _ ≤ ∫ ω, (L₁ * (c₁ ω * Real.sqrt (Q ω)) +
        (L₂ / ς ^ 2) * (Real.sqrt (Q ω) * Real.sqrt (R ω))) ∂P at hm
      rw [integral_add hrhs1_int hrhs2_int, integral_const_mul, integral_const_mul] at hm
      exact hm
    have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    have hcs_outer1 : ∫ ω, c₁ ω * Real.sqrt (Q ω) ∂P ≤
        snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
          (hf₂_psd (μ_φ (y ω))).isHermitian) ς * Real.sqrt (∫ ω, Q ω ∂P) := by
      have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun ω ↦ by
          have hξ := smallestEigenvalue_nonneg (hf₂_psd (μ_φ (y ω)))
          dsimp [c₁]; positivity)
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (by simpa using hc1_mem2 : MemLp c₁ (ENNReal.ofReal 2) P)
        (by simpa using hsqrtQ_mem2 : MemLp (fun ω ↦ Real.sqrt (Q ω)) (ENNReal.ofReal 2) P)
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hm
      have hc1_sq : ∫ ω, c₁ ω ^ 2 ∂P =
          ∫ ω, ς ^ 4 / (smallestEigenvalue (f₂ (μ_φ (y ω)))
            (hf₂_psd (μ_φ (y ω))).isHermitian + ς ^ 2) ^ 2 ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp [c₁]
        rw [div_pow]
        ring
      have hsqrtQ_sq : ∫ ω, Real.sqrt (Q ω) ^ 2 ∂P = ∫ ω, Q ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hQ_nonneg] with ω hω
        exact Real.sq_sqrt hω
      rwa [hc1_sq, hsqrtQ_sq, ← snrFactorC1_def] at hm
    have hcs_outer2 : ∫ ω, Real.sqrt (Q ω) * Real.sqrt (R ω) ∂P ≤
        Real.sqrt (∫ ω, Q ω ∂P) * Real.sqrt ((Fintype.card ι : ℝ) * ς ^ 2) := by
      have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (by simpa using hsqrtQ_mem2 : MemLp (fun ω ↦ Real.sqrt (Q ω)) (ENNReal.ofReal 2) P)
        (by simpa using hsqrtR_mem2 : MemLp (fun ω ↦ Real.sqrt (R ω)) (ENNReal.ofReal 2) P)
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hm
      have hsqrtQ_sq : ∫ ω, Real.sqrt (Q ω) ^ 2 ∂P = ∫ ω, Q ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hQ_nonneg] with ω hω
        exact Real.sq_sqrt hω
      have hsqrtR_sq : ∫ ω, Real.sqrt (R ω) ^ 2 ∂P = ∫ ω, R ω ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [hsqrtQ_sq, hsqrtR_sq] at hm
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      exact Real.sqrt_le_sqrt (hR_int_eq ▸ hgN_l2_le)
    have hsqrt_Q_le : Real.sqrt (∫ ω, Q ω ∂P) ≤
        Real.sqrt (∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P) +
          Real.sqrt (∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P) := by
      have ha_nn : 0 ≤ ∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P := by
        rw [htr_info.2]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      have hb_nn : 0 ≤ ∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      rw [hQ_int_eq, Real.sqrt_le_left (by positivity), add_pow_two,
        Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg
        (∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P)))
        (Real.sqrt_nonneg (∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P))]
    have hc2_eq : (L₂ / ς ^ 2) * Real.sqrt ((Fintype.card ι : ℝ) * ς ^ 2) =
        snrFactorC2 (Fintype.card ι) ς * L₂ := by
      rw [snrFactorC2_def, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hς.le,
        Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hς.le]
      field_simp [hς.ne']
    have hc1_g_nn : 0 ≤ snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
        (hf₂_psd (μ_φ (y ω))).isHermitian) ς := by
      rw [snrFactorC1_def]; exact Real.sqrt_nonneg _
    have hc2_g_nn : 0 ≤ snrFactorC2 (Fintype.card ι) ς := by
      rw [snrFactorC2_def]; exact Real.sqrt_nonneg _
    have hsum_nn : 0 ≤ snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
        (hf₂_psd (μ_φ (y ω))).isHermitian) ς * L₁ + snrFactorC2 (Fintype.card ι) ς * L₂ :=
      add_nonneg (mul_nonneg hc1_g_nn hL₁_nn) (mul_nonneg hc2_g_nn hL₂_nn)
    calc
      ∫ ω, ‖P[h | MeasurableSpace.comap y inferInstance] ω -
          mapVaeEstimator f₁ f₂ μ_φ 1 S_n (y ω)‖ ∂P
        ≤ L₁ * (∫ ω, c₁ ω * Real.sqrt (Q ω) ∂P) +
            (L₂ / ς ^ 2) * (∫ ω, Real.sqrt (Q ω) * Real.sqrt (R ω) ∂P) := houter_le
      _ ≤ L₁ * (snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
              (hf₂_psd (μ_φ (y ω))).isHermitian) ς * Real.sqrt (∫ ω, Q ω ∂P)) +
            (L₂ / ς ^ 2) * (Real.sqrt (∫ ω, Q ω ∂P) *
              Real.sqrt ((Fintype.card ι : ℝ) * ς ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hcs_outer1 hL₁_nn)
            (mul_le_mul_of_nonneg_left hcs_outer2 (by positivity))
      _ = (snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
              (hf₂_psd (μ_φ (y ω))).isHermitian) ς * L₁ +
            snrFactorC2 (Fintype.card ι) ς * L₂) * Real.sqrt (∫ ω, Q ω ∂P) := by
          have h1 : (L₂ / ς ^ 2) * (Real.sqrt (∫ ω, Q ω ∂P) *
              Real.sqrt ((Fintype.card ι : ℝ) * ς ^ 2)) =
              ((L₂ / ς ^ 2) * Real.sqrt ((Fintype.card ι : ℝ) * ς ^ 2)) *
                Real.sqrt (∫ ω, Q ω ∂P) := by ring
          rw [h1, hc2_eq]
          ring
      _ ≤ (snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
              (hf₂_psd (μ_φ (y ω))).isHermitian) ς * L₁ +
            snrFactorC2 (Fintype.card ι) ς * L₂) *
            (Real.sqrt (∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P) +
              Real.sqrt (∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P)) :=
          mul_le_mul_of_nonneg_left hsqrt_Q_le hsum_nn
  · -- Empty `κ` case: `EuclideanSpace ℝ κ` is a subsingleton
    have : IsEmpty κ := not_nonempty_iff.mp hκ
    have hsub_z : ∀ a b : EuclideanSpace ℝ κ, a = b := fun a b ↦ Subsingleton.elim a b
    have hlhs_zero : ∫ ω, ‖P[h | MeasurableSpace.comap y inferInstance] ω -
        mapVaeEstimator f₁ f₂ μ_φ 1 S_n (y ω)‖ ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hcme_ae] with ω hω
      rw [hω, mapVaeEstimator_def]
      have hconst : ∀ z₀, tFun (z₀, y ω) = condLmmse f₁ f₂ 1 S_n (μ_φ (y ω)) (y ω) :=
        fun z₀ ↦ congr_arg (fun a ↦ condLmmse f₁ f₂ 1 S_n a (y ω)) (hsub_z z₀ (μ_φ (y ω)))
      simp [hconst, probReal_univ]
    have hmean_zero : ∀ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 = 0 := fun ω ↦ by
      rw [hsub_z (posteriorLatentMean z y P (y ω)) (μ_φ (y ω)), sub_self, norm_zero, sq, mul_zero]
    have htr_zero : ∀ ω, (posteriorLatentCov z y P (y ω)).trace = 0 := fun ω ↦ by
      rw [posteriorLatentCov_def]
      simp [Matrix.trace]
    simp [hlhs_zero, hmean_zero]

/-! ### 2. Constant-Trace Specialization & MSE-Optimality under Deterministic Compression -/

/-- When the posterior covariance trace `(posteriorLatentCov z y P (y ω)).trace` is `P`-a.e. equal
to a constant `c`, `cme_mapVae_expected_dist_le` recovers the literal unaveraged expression
`\sqrt{\tr(C_{p_\theta(z|y)})}` of `\label{eq:cme_bound_exp}`. -/
theorem cme_mapVae_expected_dist_le_of_const_trace {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ κ} (hz : MemLp z 2 P)
    {h n y : Ω → EuclideanSpace ℂ ι} (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hy : ∀ ω, y ω = h ω + n ω)
    {ς : ℝ} (hς : 0 < ς)
    (hn : HasLaw n (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P)
    (hindep : IndepFun (fun ω ↦ (z ω, h ω)) n P)
    {f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι} {L₁ : ℝ}
    (hL₁ : ∀ a b, ‖f₁ a - f₁ b‖ ≤ L₁ * ‖a - b‖)
    {f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ} {L₂ : ℝ}
    (hL₂ : ∀ a b, ‖f₂ a - f₂ b‖ ≤ L₂ * ‖a - b‖)
    (hf₂_psd : ∀ a, (f₂ a).PosSemidef)
    (h_cg : condDistrib h z P =ᵐ[P.map z] cgDecoderKernel f₁ f₂)
    {μ_φ : EuclideanSpace ℂ ι → EuclideanSpace ℝ κ}
    (hμ_φ : MemLp (fun ω ↦ μ_φ (y ω)) 2 P)
    {c : ℝ} (htr_const : ∀ᵐ ω ∂P, (posteriorLatentCov z y P (y ω)).trace = c) :
    ∫ ω, ‖P[h | MeasurableSpace.comap y inferInstance] ω -
        mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)‖ ∂P ≤
      (snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
          (hf₂_psd (μ_φ (y ω))).isHermitian) ς * L₁ +
        snrFactorC2 (Fintype.card ι) ς * L₂) *
      (Real.sqrt c +
        Real.sqrt (∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P)) := by
  have hmain := cme_mapVae_expected_dist_le hz hh_meas hn_meas hy hς hn hindep hL₁ hL₂ hf₂_psd
    h_cg hμ_φ
  have htr_int : ∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P = c := by
    rw [integral_congr_ae htr_const, integral_const, probReal_univ, one_smul]
  rwa [htr_int] at hmain

/-- MSE-optimality under deterministic latent compression (`subsec:convergence`, lines 244–249):
when `z =ᵐ[P] fun ω ↦ μ_φ (y ω)` for a deterministic map `μ_φ`, both the expected posterior
covariance trace and the first-moment mismatch vanish, so the MAP-VAE estimator agrees almost
everywhere with the conditional mean estimator `P[h | mY]`. -/
theorem cme_eq_mapVae_ae_of_deterministic_latent {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ κ} (hz : MemLp z 2 P)
    {h n y : Ω → EuclideanSpace ℂ ι} (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hy : ∀ ω, y ω = h ω + n ω)
    {ς : ℝ} (hς : 0 < ς)
    (hn : HasLaw n (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P)
    (hindep : IndepFun (fun ω ↦ (z ω, h ω)) n P)
    {f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι} {L₁ : ℝ}
    (hL₁ : ∀ a b, ‖f₁ a - f₁ b‖ ≤ L₁ * ‖a - b‖)
    {f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ} {L₂ : ℝ}
    (hL₂ : ∀ a b, ‖f₂ a - f₂ b‖ ≤ L₂ * ‖a - b‖)
    (hf₂_psd : ∀ a, (f₂ a).PosSemidef)
    (h_cg : condDistrib h z P =ᵐ[P.map z] cgDecoderKernel f₁ f₂)
    {μ_φ : EuclideanSpace ℂ ι → EuclideanSpace ℝ κ} (hμ_φ_meas : Measurable μ_φ)
    (hz_det : z =ᵐ[P] fun ω ↦ μ_φ (y ω)) :
    P[h | MeasurableSpace.comap y inferInstance] =ᵐ[P]
      fun ω ↦ mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω) := by
  have hy_meas : Measurable y := by
    rw [funext hy]; exact hh_meas.add hn_meas
  have hμ_φ : MemLp (fun ω ↦ μ_φ (y ω)) 2 P := hz.ae_eq hz_det
  have hh_mem2 : MemLp h 2 P := memLp_two_signal_of_cgDecoderKernel hz hh_meas hL₁ hL₂ hf₂_psd h_cg
  have hn_mem2 : MemLp n 2 P := (integral_norm_sq_complexGaussianEuclidean_isotropic hn).1
  have hy_mem2 : MemLp y 2 P := (hh_mem2.add hn_mem2).ae_eq
    (Filter.Eventually.of_forall fun ω ↦ (hy ω).symm)
  have hf₁_cont : Continuous f₁ := continuous_of_norm_sub_le hL₁
  have hf₂_cont : Continuous f₂ := continuous_of_norm_sub_le (F := Matrix ι ι ℂ) hL₂
  have hz_ce_ae : P[z | MeasurableSpace.comap y inferInstance] =ᵐ[P] fun ω ↦ μ_φ (y ω) := by
    have hsm : StronglyMeasurable[MeasurableSpace.comap y inferInstance]
        (fun ω ↦ μ_φ (y ω)) :=
      (hμ_φ_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce_det : P[fun ω ↦ μ_φ (y ω) | MeasurableSpace.comap y inferInstance] =
        fun ω ↦ μ_φ (y ω) :=
      condExp_of_stronglyMeasurable hy_meas.comap_le hsm (hμ_φ.integrable one_le_two)
    exact (condExp_congr_ae hz_det).trans (ae_of_all P fun ω ↦ congrFun hce_det ω)
  have htr_zero : ∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P = 0 := by
    rw [(integral_trace_posteriorLatentCov_eq hz hy_meas).2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz_det, hz_ce_ae] with ω hω₁ hω₂
    simp only [hω₁, hω₂, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Pi.zero_apply]
  have hmean_zero : ∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [posteriorLatentMean_ae_eq_condExp hz hy_meas, hz_ce_ae] with ω hω₁ hω₂
    simp only [hω₁, hω₂, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Pi.zero_apply]
  have hbd := cme_mapVae_expected_dist_le hz hh_meas hn_meas hy hς hn hindep hL₁ hL₂ hf₂_psd
    h_cg hμ_φ
  rw [htr_zero, hmean_zero, Real.sqrt_zero, add_zero, mul_zero] at hbd
  have hmap_mem2 : MemLp (fun ω ↦ mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)) 2 P := by
    have hf₁_mu : MemLp (fun ω ↦ f₁ (μ_φ (y ω))) 2 P := by
      let K₁ := max L₁ 0
      have hdom : MemLp (fun ω ↦ ‖f₁ 0‖ + K₁ * ‖μ_φ (y ω)‖) 2 P :=
        (memLp_const ‖f₁ 0‖).add (hμ_φ.norm.const_mul K₁)
      refine MemLp.of_le_mul (c := 1) hdom
        (hf₁_cont.comp_aestronglyMeasurable hμ_φ.aestronglyMeasurable) ?_
      filter_upwards with ω
      rw [one_mul, Real.norm_of_nonneg (by have : 0 ≤ K₁ := le_max_right _ _; positivity)]
      have h1 : ‖f₁ (μ_φ (y ω))‖ ≤ ‖f₁ 0‖ + ‖f₁ (μ_φ (y ω)) - f₁ 0‖ := by
        simpa using norm_add_le (f₁ 0) (f₁ (μ_φ (y ω)) - f₁ 0)
      have h2 : ‖f₁ (μ_φ (y ω)) - f₁ 0‖ ≤ K₁ * ‖μ_φ (y ω)‖ := by
        simpa [sub_zero] using (hL₁ (μ_φ (y ω)) 0).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (norm_nonneg _))
      linarith
    have hdom : MemLp (fun ω ↦ 3 * ‖f₁ (μ_φ (y ω))‖ + 2 * ‖y ω‖) 2 P :=
      (hf₁_mu.norm.const_mul 3).add (hy_mem2.norm.const_mul 2)
    have hcont := continuous_condLmmse_one hf₁_cont hf₂_cont hf₂_psd hς
    have heq : (fun ω ↦ mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)) =
        fun ω ↦ condLmmse f₁ f₂ 1 ((ς ^ 2 : ℂ) • 1) (μ_φ (y ω)) (y ω) :=
      funext fun ω ↦ mapVaeEstimator_def f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)
    rw [heq]
    refine MemLp.of_le_mul (c := 1) hdom
      (hcont.comp_aestronglyMeasurable
        (hμ_φ.aestronglyMeasurable.prodMk hy_mem2.aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact norm_condLmmse_one_le f₁ f₂ hς hf₂_psd (μ_φ (y ω)) (y ω)
  have hlhs_int : Integrable (fun ω ↦
      ‖P[h | MeasurableSpace.comap y inferInstance] ω -
        mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)‖) P :=
    ((integrable_condExp (m := MeasurableSpace.comap y inferInstance) (μ := P) (f := h)).sub
      (hmap_mem2.integrable one_le_two)).norm
  have hzero_int : ∫ ω, ‖P[h | MeasurableSpace.comap y inferInstance] ω -
      mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)‖ ∂P = 0 :=
    le_antisymm hbd (integral_nonneg fun _ ↦ norm_nonneg _)
  have hae_zero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hlhs_int).mp hzero_int
  filter_upwards [hae_zero] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp hω)

/-! ### 3. Conditional Bias-Variance Tradeoff Asymptotics -/

/-- Low-SNR asymptotic vanishing of `snrFactorC2 N ς = √(N / ς²)` as `ς → ∞`
(`content/model.tex:259`). -/
theorem tendsto_snrFactorC2_atTop (N : ℕ) :
    Filter.Tendsto (snrFactorC2 N) Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun ς : ℝ ↦ (N : ℝ) / ς ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdiv
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun ς ↦ (snrFactorC2_def N ς).symm

/-- High-SNR asymptotic vanishing of `snrFactorC1` as `ς → 0⁺` whenever the noiseless encoder-fed
decoder covariance is almost surely strictly positive definite (`content/model.tex:259`). -/
theorem tendsto_snrFactorC1_nhdsGT_zero {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h w : Ω → EuclideanSpace ℂ ι} (hh : AEMeasurable h P) (hw : AEMeasurable w P)
    {μ_φ : EuclideanSpace ℂ ι → EuclideanSpace ℝ κ} (hμ_φ : Continuous μ_φ)
    {f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ} (hf₂_cont : Continuous f₂)
    (hf₂_psd : ∀ a, (f₂ a).PosSemidef)
    (hξ_pos : ∀ᵐ ω ∂P,
      0 < smallestEigenvalue (f₂ (μ_φ (h ω))) (hf₂_psd (μ_φ (h ω))).isHermitian) :
    Filter.Tendsto
      (fun ς : ℝ ↦ snrFactorC1 P
        (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (h ω + ς • w ω)))
          (hf₂_psd (μ_φ (h ω + ς • w ω))).isHermitian) ς)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let ξFun : EuclideanSpace ℂ ι → ℝ :=
    fun u ↦ smallestEigenvalue (f₂ (μ_φ u)) (hf₂_psd (μ_φ u)).isHermitian
  have hξFun_cont : Continuous ξFun := by
    have heq : ξFun = fun u ↦ smallestEigenvalue (hermitianPart (f₂ (μ_φ u)))
        (isHermitian_hermitianPart (f₂ (μ_φ u))) := by
      ext u
      dsimp [ξFun]
      rw [smallestEigenvalue_def, smallestEigenvalue_def]
      congr 1
      exact (hermitianPart_eq_self (hf₂_psd (μ_φ u)).isHermitian).symm
    rw [heq]
    exact continuous_smallestEigenvalue_hermitianPart.comp (hf₂_cont.comp hμ_φ)
  have hint_lim : Filter.Tendsto
      (fun ς : ℝ ↦ ∫ ω, ς ^ 4 / (ξFun (h ω + ς • w ω) + ς ^ 2) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · refine Filter.Eventually.of_forall fun ς ↦ ?_
      have hm_u : AEMeasurable (fun ω ↦ h ω + ς • w ω) P := hh.add (hw.const_smul ς)
      have hm_ξ : AEMeasurable (fun ω ↦ ξFun (h ω + ς • w ω)) P :=
        hξFun_cont.measurable.comp_aemeasurable hm_u
      exact
        (aemeasurable_const.div ((hm_ξ.add aemeasurable_const).pow_const 2)).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun ς (hς : 0 < ς) ↦
        Filter.Eventually.of_forall fun ω ↦ ?_
      have hξ_nn : 0 ≤ ξFun (h ω + ς • w ω) := smallestEigenvalue_nonneg (hf₂_psd _)
      have hden_pos : 0 < ξFun (h ω + ς • w ω) + ς ^ 2 :=
        add_pos_of_nonneg_of_pos hξ_nn (sq_pos_of_pos hς)
      rw [Real.norm_of_nonneg (by positivity)]
      rw [div_le_one (sq_pos_of_pos hden_pos)]
      have hle : ς ^ 2 ≤ ξFun (h ω + ς • w ω) + ς ^ 2 := le_add_of_nonneg_left hξ_nn
      calc
        ς ^ 4 = (ς ^ 2) ^ 2 := by ring
        _ ≤ (ξFun (h ω + ς • w ω) + ς ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg ς) hle 2
    · filter_upwards [hξ_pos] with ω hω
      have hid_lim : Filter.Tendsto (fun ς : ℝ ↦ ς) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
      have hu_lim : Filter.Tendsto (fun ς : ℝ ↦ h ω + ς • w ω)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (h ω)) := by
        simpa using tendsto_const_nhds.add (hid_lim.smul_const (w ω))
      have hden_lim : Filter.Tendsto (fun ς : ℝ ↦ (ξFun (h ω + ς • w ω) + ς ^ 2) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ξFun (h ω) + 0 ^ 2) ^ 2)) :=
        (((hξFun_cont.tendsto (h ω)).comp hu_lim).add (hid_lim.pow 2)).pow 2
      have hnum_lim : Filter.Tendsto (fun ς : ℝ ↦ ς ^ 4)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ 4)) := hid_lim.pow 4
      have hden_ne : (ξFun (h ω) + 0 ^ 2) ^ 2 ≠ 0 := by
        have hω' : 0 < ξFun (h ω) := hω
        positivity
      have hdiv : Filter.Tendsto (fun ς : ℝ ↦ ς ^ 4 / (ξFun (h ω + ς • w ω) + ς ^ 2) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ 4 / (ξFun (h ω) + 0 ^ 2) ^ 2)) :=
        hnum_lim.div hden_lim hden_ne
      simpa only [zero_pow (by positivity : 4 ≠ 0), zero_div] using hdiv
  simp only [integral_zero] at hint_lim
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hint_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun ς ↦ (snrFactorC1_def P _ ς).symm

end Papers.arxiv_2307_05352
