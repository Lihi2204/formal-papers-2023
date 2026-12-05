module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01310.AcquisitionLemmas
public import Papers.arxiv_2302_01310.ExpectationConvergence
public import Papers.arxiv_2302_01310.PosteriorLimits
public import Papers.arxiv_2302_01310.RandomConvergence
public import Papers.arxiv_2302_01310.Witness

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Convergence

/-!
# Full Uniform C-MOKG Convergence and Consistency of C-MOKG

Formalization of Corollary `thm:app-cmokg-r-unif-zero` (full almost-sure uniform convergence of
C-MOKG to zero under random scalarizations) and Theorem `thm:consistency` / `thm:app-consistency`
(asymptotic consistency of C-MOKG recommendations, both almost surely and in mean, for both random
scalarizations and expectation over scalarizations), together with end-to-end instantiations on the
concrete non-degenerate witness in `Witness.lean`, from Buckingham, Rojas Gonzalez, and Branke
(arXiv:2302.01310v3).

## Main declarations

* Full uniform convergence (`thm:app-cmokg-r-unif-zero`, `paper.tex` lines 1458–1476):
  `tendsto_residUncertAt_zero_ae_of_const_sub_limitMean`,
  `tendsto_supCmokgAt_zero_ae_of_random`.
* Consistency of C-MOKG (`thm:consistency`, `thm:app-consistency`, `paper.tex` lines 670–675,
  1305–1310, 1478–1504):
  `consistency_ae_of_const_sub_limitMean`,
  `consistency_L1_of_const_sub_limitMean`,
  `consistency_cmokg_random`,
  `consistency_cmokg_expectation`.
* End-to-end non-vacuity instantiations:
  `witModel_consistency_random_at_lam0`,
  `witModel_consistency_expectation_at_lam0`,
  `witModel_consistency_random`,
  `witModel_consistency_expectation`,
  `witModel_liminf_supCmokgAt_zero_at_lam0`,
  `witModel_liminf_supCmokgAt_zero`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

section CoreFromConstSubLimitMean

variable {X Ω : Type*} {M : ℕ}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `f - μ_∞` has almost surely constant sample paths, then for every `λ ∈ ℝ^M` the residual
uncertainty `H_n(λ)` converges to `0` almost surely as `n → ∞` (`paper.tex` lines 1464–1472). -/
theorem tendsto_residUncertAt_zero_ae_of_const_sub_limitMean
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam_meas : ∀ k, Measurable (lamSeq k)) (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hconstF : ∀ᵐ ω ∂P, ∀ u x : X,
      f ω u - limitMean P hf hlam_meas hε_meas hx hm ω u =
        f ω x - limitMean P hf hlam_meas hε_meas hx hm ω x)
    (lam : EuclideanSpace ℝ (Fin M)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam)
        atTop (𝓝 0) := by
  let ℱ := obsFiltration hf hlam_meas hε_meas hx hm
  let μ_inf := limitMean P hf hlam_meas hε_meas hx hm
  have hgl : HasGaussianLaw f P := hgp.hasGaussianLaw_continuousMap
  have hmax_int : Integrable (fun ω ↦ maxScalarized (f ω) lam) P := by
    refine ((hgl.memLp_norm_continuousMap (p := 1) (by simp)).integrable le_rfl |>.const_mul
      ‖lam‖).mono' ((continuous_maxScalarized_path lam).measurable.comp hf).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using abs_maxScalarized_le_mul_norm (f ω) lam
  have hμ_lim := tendsto_postMeanCont_ae hμ₀ hK₀ hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep
  have hlevy : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ P[fun ω' ↦ maxScalarized (f ω') lam | ℱ n] ω) atTop
        (𝓝 (P[fun ω' ↦ maxScalarized (f ω') lam | ⨆ n, ℱ n] ω)) :=
    tendsto_ae_condExp (ℱ := ℱ) (fun ω' ↦ maxScalarized (f ω') lam)
  have hres_eq : ∀ᵐ ω ∂P, ∀ n,
      residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam =
        P[fun ω' ↦ maxScalarized (f ω') lam | ℱ n] ω -
          maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule n
            (histVal f lamSeq εSeq xRule mRule n ω)) lam :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [residUncertAt_ae_eq_condExp (σ := σ) hf hgp hlam_meas hε_meas hx hm n lam]
        with ω hω
      have hfn : (⇑(postMeanCont hμ₀ hK₀ σ xRule mRule n
          (histVal f lamSeq εSeq xRule mRule n ω)) : X → EuclideanSpace ℝ (Fin M)) =
          postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω) :=
        funext fun y ↦ postMeanCont_apply hμ₀ hK₀ σ xRule mRule n _ y
      simpa only [ℱ, hfn] using hω
  let x₀ : X := Classical.arbitrary X
  have hm_le : ⨆ n, ℱ n ≤ ‹MeasurableSpace Ω› := iSup_le fun n ↦ (ℱ.le n)
  let L : C(X, EuclideanSpace ℝ (Fin M)) →L[ℝ] ℝ :=
    { toFun := fun γ ↦ linearScalarize lam (γ x₀)
      map_add' := fun u v ↦ by simp only [linearScalarize_def, ContinuousMap.add_apply,
        inner_add_right]
      map_smul' := fun r u ↦ by simp only [linearScalarize_def, ContinuousMap.smul_apply,
        inner_smul_right, RingHom.id_apply, smul_eq_mul]
      cont := by
        have : (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ linearScalarize lam (γ x₀)) =
            fun γ ↦ ⟪lam, γ x₀⟫ := funext fun γ ↦ linearScalarize_def lam (γ x₀)
        rw [this]
        exact continuous_const.inner (continuous_eval_const x₀) }
  have hmax_ae_eq : (fun ω ↦ maxScalarized (f ω) lam) =ᵐ[P]
      fun ω ↦ linearScalarize lam (f ω x₀ - μ_inf ω x₀) + maxScalarized (μ_inf ω) lam := by
    filter_upwards [hconstF] with ω hω
    have hshift : ∀ x : X,
        linearScalarize lam (f ω x) =
          linearScalarize lam (f ω x₀ - μ_inf ω x₀) + linearScalarize lam (μ_inf ω x) := by
      intro x
      have hx_eq : f ω x = (f ω x₀ - μ_inf ω x₀) + μ_inf ω x := by
        have h := hω x x₀
        have h' : f ω x + μ_inf ω x₀ = f ω x₀ + μ_inf ω x := by
          rw [sub_eq_sub_iff_add_eq_add] at h
          simpa only [add_comm] using h
        exact (eq_sub_of_add_eq h').trans (by abel)
      rw [hx_eq]
      simp only [linearScalarize_def, inner_add_right]
    refine le_antisymm ?_ ?_
    · rw [maxScalarized_le_iff]
      intro x
      rw [hshift x]
      exact add_le_add_right (le_maxScalarized (μ_inf ω) lam x) _
    · obtain ⟨xStar, hxStar⟩ := exists_eq_maxScalarized (μ_inf ω) lam
      calc linearScalarize lam (f ω x₀ - μ_inf ω x₀) + maxScalarized (μ_inf ω) lam
          = linearScalarize lam (f ω x₀ - μ_inf ω x₀) + linearScalarize lam (μ_inf ω xStar) := by
            rw [hxStar]
        _ = linearScalarize lam (f ω xStar) := (hshift xStar).symm
        _ ≤ maxScalarized (f ω) lam := le_maxScalarized (f ω) lam xStar
  have hμ_eq : μ_inf = P[f | ⨆ n, ℱ n] := by
    change limitMean P hf hlam_meas hε_meas hx hm =
      P[f | ⨆ n, obsFiltration hf hlam_meas hε_meas hx hm n]
    rw [limitMean_def, obsFiltrationSup_def]
  have hf_x0_int : Integrable (fun ω ↦ L (f ω)) P :=
    L.integrable_comp hgl.integrable_continuousMap
  have hμ_int : Integrable μ_inf P := by
    rw [hμ_eq]
    exact integrable_condExp
  have hμ_x0_int : Integrable (fun ω ↦ L (μ_inf ω)) P := L.integrable_comp hμ_int
  have hμ_sm : StronglyMeasurable[⨆ n, ℱ n] μ_inf := by
    rw [hμ_eq]
    exact stronglyMeasurable_condExp
  have hmax_μ_sm : StronglyMeasurable[⨆ n, ℱ n] (fun ω ↦ maxScalarized (μ_inf ω) lam) :=
    (continuous_maxScalarized_path lam).comp_stronglyMeasurable hμ_sm
  have hmax_μ_int : Integrable (fun ω ↦ maxScalarized (μ_inf ω) lam) P := by
    refine ((hμ_int.norm).const_mul ‖lam‖).mono'
      (hmax_μ_sm.mono hm_le).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using abs_maxScalarized_le_mul_norm (μ_inf ω) lam
  have hce_zero :
      P[fun ω ↦ linearScalarize lam (f ω x₀ - μ_inf ω x₀) | ⨆ n, ℱ n] =ᵐ[P] 0 := by
    have hsplit : (fun ω ↦ linearScalarize lam (f ω x₀ - μ_inf ω x₀)) =
        (fun ω ↦ L (f ω)) - fun ω ↦ L (μ_inf ω) := by
      ext ω
      simp only [Pi.sub_apply, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        linearScalarize_def, inner_sub_right]
    have hcomm : (fun ω ↦ L (μ_inf ω)) =ᵐ[P] P[fun ω ↦ L (f ω) | ⨆ n, ℱ n] := by
      rw [hμ_eq]
      exact L.comp_condExp_comm (m := ⨆ n, ℱ n) hgl.integrable_continuousMap
    have hLμ_sm : StronglyMeasurable[⨆ n, ℱ n] (fun ω ↦ L (μ_inf ω)) :=
      L.continuous.comp_stronglyMeasurable hμ_sm
    have hce_Lμ : P[fun ω ↦ L (μ_inf ω) | ⨆ n, ℱ n] = fun ω ↦ L (μ_inf ω) :=
      condExp_of_stronglyMeasurable hm_le hLμ_sm hμ_x0_int
    rw [hsplit]
    filter_upwards [condExp_sub hf_x0_int hμ_x0_int (⨆ n, ℱ n), hcomm] with ω hsub hω
    rw [hsub, Pi.sub_apply, hce_Lμ, ← hω, sub_self]; rfl
  have hce_max_eq :
      P[fun ω ↦ maxScalarized (f ω) lam | ⨆ n, ℱ n] =ᵐ[P]
        fun ω ↦ maxScalarized (μ_inf ω) lam := by
    have hshift_int : Integrable (fun ω ↦ linearScalarize lam (f ω x₀ - μ_inf ω x₀)) P := by
      have heq : (fun ω ↦ linearScalarize lam (f ω x₀ - μ_inf ω x₀)) =
          fun ω ↦ L (f ω) - L (μ_inf ω) := by
        ext ω
        simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          linearScalarize_def, inner_sub_right]
      rw [heq]; exact hf_x0_int.sub hμ_x0_int
    have hcongr := condExp_congr_ae (m := ⨆ n, ℱ n) hmax_ae_eq
    have hadd := condExp_add hshift_int hmax_μ_int (⨆ n, ℱ n)
    have hself : P[fun ω ↦ maxScalarized (μ_inf ω) lam | ⨆ n, ℱ n] =
        fun ω ↦ maxScalarized (μ_inf ω) lam :=
      condExp_of_stronglyMeasurable hm_le hmax_μ_sm hmax_μ_int
    filter_upwards [hcongr, hadd, hce_zero] with ω hc ha hz
    change P[fun ω' ↦ maxScalarized (f ω') lam | ⨆ n, ℱ n] ω = maxScalarized (μ_inf ω) lam
    rw [hc]
    have ha' : P[fun ω' ↦ linearScalarize lam (f ω' x₀ - μ_inf ω' x₀) +
        maxScalarized (μ_inf ω') lam | ⨆ n, ℱ n] ω =
        P[fun ω' ↦ linearScalarize lam (f ω' x₀ - μ_inf ω' x₀) | ⨆ n, ℱ n] ω +
          P[fun ω' ↦ maxScalarized (μ_inf ω') lam | ⨆ n, ℱ n] ω := ha
    rw [ha', hz, Pi.zero_apply, zero_add, hself]
  filter_upwards [hμ_lim, hlevy, hres_eq, hce_max_eq] with ω hμω hlω hrω hceω
  have hmax_lim : Tendsto
      (fun n ↦ maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule n
        (histVal f lamSeq εSeq xRule mRule n ω)) lam)
      atTop (𝓝 (maxScalarized (μ_inf ω) lam)) :=
    ((continuous_maxScalarized_path lam).tendsto _).comp hμω
  have hsub_lim : Tendsto
      (fun n ↦ P[fun ω' ↦ maxScalarized (f ω') lam | ℱ n] ω -
        maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule n
          (histVal f lamSeq εSeq xRule mRule n ω)) lam)
      atTop (𝓝 0) := by
    simpa only [hceω, sub_self] using hlω.sub hmax_lim
  exact hsub_lim.congr fun n ↦ (hrω n).symm

/-- **Almost-sure recommendation consistency from constant `f - μ_∞`** (`paper.tex` lines
1480–1504): if `f - μ_∞` has almost surely constant sample paths, then for every `λ ∈ ℝ^M` and any
choice of posterior-mean maximizers `xRec n ω ∈ argmax_{x ∈ X} λ · μ_n(x)`, the true scalarized
value `λ · f(xRec n ω)` converges almost surely to `max_{x ∈ X} λ · f(x)`. -/
theorem consistency_ae_of_const_sub_limitMean
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam_meas : ∀ k, Measurable (lamSeq k)) (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hconstF : ∀ᵐ ω ∂P, ∀ u x : X,
      f ω u - limitMean P hf hlam_meas hε_meas hx hm ω u =
        f ω x - limitMean P hf hlam_meas hε_meas hx hm ω x)
    (lam : EuclideanSpace ℝ (Fin M))
    (xRec : ℕ → Ω → X)
    (hxRec : ∀ n, ∀ᵐ ω ∂P,
      IsRecMaximizer
        (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        lam (xRec n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ linearScalarize lam (f ω (xRec n ω)))
        atTop (𝓝 (maxScalarized (f ω) lam)) := by
  let μ_inf := limitMean P hf hlam_meas hε_meas hx hm
  have hμ_lim := tendsto_postMeanCont_ae hμ₀ hK₀ hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep
  have hxRec_all : ∀ᵐ ω ∂P, ∀ n,
      IsRecMaximizer
        (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        lam (xRec n ω) :=
    ae_all_iff.mpr hxRec
  filter_upwards [hμ_lim, hconstF, hxRec_all] with ω hμω hcfω hrecω
  obtain ⟨xStar, hxStar⟩ := exists_eq_maxScalarized (f ω) lam
  have hgap_lim : Tendsto
      (fun n ↦ maxScalarized (f ω) lam - linearScalarize lam (f ω (xRec n ω)))
      atTop (𝓝 0) := by
    let g_err : ℕ → ℝ := fun n ↦
      2 * ‖lam‖ * ‖postMeanCont hμ₀ hK₀ σ xRule mRule n
        (histVal f lamSeq εSeq xRule mRule n ω) - μ_inf ω‖
    have hg_lim : Tendsto g_err atTop (𝓝 0) := by
      have hdist : Tendsto
          (fun n ↦ ‖postMeanCont hμ₀ hK₀ σ xRule mRule n
            (histVal f lamSeq εSeq xRule mRule n ω) - μ_inf ω‖)
          atTop (𝓝 0) := by
        have hsub : Tendsto
            (fun n ↦ postMeanCont hμ₀ hK₀ σ xRule mRule n
              (histVal f lamSeq εSeq xRule mRule n ω) - μ_inf ω)
            atTop (𝓝 (μ_inf ω - μ_inf ω)) :=
          hμω.sub tendsto_const_nhds
        simpa only [sub_self, norm_zero] using hsub.norm
      simpa only [mul_zero] using hdist.const_mul (2 * ‖lam‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_lim
      (fun n ↦ sub_nonneg.mpr (le_maxScalarized (f ω) lam (xRec n ω))) fun n ↦ ?_
    let μn := postMeanCont hμ₀ hK₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)
    have hconst_scal :
        linearScalarize lam (f ω xStar) - linearScalarize lam (μ_inf ω xStar) =
          linearScalarize lam (f ω (xRec n ω)) - linearScalarize lam (μ_inf ω (xRec n ω)) := by
      have hsub := congrArg (linearScalarize lam) (hcfω xStar (xRec n ω))
      simpa only [linearScalarize_def, inner_sub_right] using hsub
    have hrec_le : linearScalarize lam (μn xStar) ≤ linearScalarize lam (μn (xRec n ω)) := by
      have h1 : linearScalarize lam (μn xStar) ≤ maxScalarized μn lam :=
        le_maxScalarized μn lam xStar
      have h2 : linearScalarize lam (μn (xRec n ω)) = maxScalarized μn lam := by
        have hr := (isRecMaximizer_iff _ _ _).mp (hrecω n)
        have hfn : (⇑μn : X → EuclideanSpace ℝ (Fin M)) =
            postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω) :=
          funext fun y ↦ postMeanCont_apply hμ₀ hK₀ σ xRule mRule n _ y
        simpa only [hfn] using hr
      linarith
    have hb1 : linearScalarize lam (μ_inf ω xStar) - linearScalarize lam (μn xStar) ≤
        ‖lam‖ * ‖μn - μ_inf ω‖ := by
      have heq : linearScalarize lam (μ_inf ω xStar) - linearScalarize lam (μn xStar) =
          -linearScalarize lam ((μn - μ_inf ω) xStar) := by
        simp only [linearScalarize_def, ContinuousMap.sub_apply, inner_sub_right, neg_sub]
      rw [heq]
      calc -linearScalarize lam ((μn - μ_inf ω) xStar)
          ≤ |linearScalarize lam ((μn - μ_inf ω) xStar)| := neg_le_abs _
        _ ≤ ‖lam‖ * ‖(μn - μ_inf ω) xStar‖ := abs_linearScalarize_le_mul_norm _ _
        _ ≤ ‖lam‖ * ‖μn - μ_inf ω‖ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)
    have hb2 : linearScalarize lam (μn (xRec n ω)) - linearScalarize lam (μ_inf ω (xRec n ω)) ≤
        ‖lam‖ * ‖μn - μ_inf ω‖ := by
      have heq : linearScalarize lam (μn (xRec n ω)) - linearScalarize lam (μ_inf ω (xRec n ω)) =
          linearScalarize lam ((μn - μ_inf ω) (xRec n ω)) := by
        simp only [linearScalarize_def, ContinuousMap.sub_apply, inner_sub_right]
      rw [heq]
      calc linearScalarize lam ((μn - μ_inf ω) (xRec n ω))
          ≤ |linearScalarize lam ((μn - μ_inf ω) (xRec n ω))| := le_abs_self _
        _ ≤ ‖lam‖ * ‖(μn - μ_inf ω) (xRec n ω)‖ := abs_linearScalarize_le_mul_norm _ _
        _ ≤ ‖lam‖ * ‖μn - μ_inf ω‖ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)
    calc maxScalarized (f ω) lam - linearScalarize lam (f ω (xRec n ω))
        = linearScalarize lam (f ω xStar) - linearScalarize lam (f ω (xRec n ω)) := by rw [hxStar]
      _ = (linearScalarize lam (μ_inf ω xStar) - linearScalarize lam (μn xStar)) +
          (linearScalarize lam (μn (xRec n ω)) - linearScalarize lam (μ_inf ω (xRec n ω))) +
          (linearScalarize lam (μn xStar) - linearScalarize lam (μn (xRec n ω))) := by linarith
      _ ≤ ‖lam‖ * ‖μn - μ_inf ω‖ + ‖lam‖ * ‖μn - μ_inf ω‖ + 0 := by linarith
      _ = g_err n := by dsimp only [g_err, μn]; ring
  have heq : (fun n ↦ linearScalarize lam (f ω (xRec n ω))) =
      fun n ↦ maxScalarized (f ω) lam -
        (maxScalarized (f ω) lam - linearScalarize lam (f ω (xRec n ω))) := by
    ext n; ring
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hgap_lim

/-- **Mean (`L¹`) recommendation consistency from almost-sure consistency** (`thm:consistency` /
`thm:app-consistency`): dominated convergence with the integrable bound
`|λ · f(xRec n ω) - max_{x ∈ X} λ · f(x)| ≤ 2 ‖λ‖ ‖f ω‖` yields both `L¹` convergence
`∫ |λ · f(xRec n ω) - max λ · f| ∂P → 0` and convergence of expectations
`∫ λ · f(xRec n ω) ∂P → ∫ max λ · f ∂P`. -/
theorem consistency_L1_of_const_sub_limitMean
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam_meas : ∀ k, Measurable (lamSeq k)) (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hconstF : ∀ᵐ ω ∂P, ∀ u x : X,
      f ω u - limitMean P hf hlam_meas hε_meas hx hm ω u =
        f ω x - limitMean P hf hlam_meas hε_meas hx hm ω x)
    (lam : EuclideanSpace ℝ (Fin M))
    (xRec : ℕ → Ω → X)
    (hxRec_meas : ∀ n, Measurable (xRec n))
    (hxRec : ∀ n, ∀ᵐ ω ∂P,
      IsRecMaximizer
        (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        lam (xRec n ω)) :
    Tendsto
      (fun n ↦ ∫ ω, |linearScalarize lam (f ω (xRec n ω)) - maxScalarized (f ω) lam| ∂P)
      atTop (𝓝 0) ∧
    Tendsto
      (fun n ↦ ∫ ω, linearScalarize lam (f ω (xRec n ω)) ∂P)
      atTop (𝓝 (∫ ω, maxScalarized (f ω) lam ∂P)) := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  have hgl : HasGaussianLaw f P := hgp.hasGaussianLaw_continuousMap
  have hnorm_int : Integrable (fun ω ↦ ‖f ω‖) P :=
    (hgl.memLp_norm_continuousMap (p := 1) (by simp)).integrable le_rfl
  have hdom : Integrable (fun ω ↦ 2 * ‖lam‖ * ‖f ω‖) P := hnorm_int.const_mul (2 * ‖lam‖)
  have hmeas_rec : ∀ n, Measurable fun ω ↦ linearScalarize lam (f ω (xRec n ω)) := fun n ↦ by
    have heq : (fun ω ↦ linearScalarize lam (f ω (xRec n ω))) =
        fun ω ↦ ⟪lam, f ω (xRec n ω)⟫ := funext fun ω ↦ linearScalarize_def lam _
    rw [heq]
    exact (continuous_const.inner continuous_eval).measurable.comp (hf.prodMk (hxRec_meas n))
  have hmeas_max : Measurable fun ω ↦ maxScalarized (f ω) lam :=
    (continuous_maxScalarized_path lam).measurable.comp hf
  have hae := consistency_ae_of_const_sub_limitMean hμ₀ hK₀ hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hconstF lam xRec hxRec
  have hbound : ∀ n ω, |linearScalarize lam (f ω (xRec n ω)) - maxScalarized (f ω) lam| ≤
      2 * ‖lam‖ * ‖f ω‖ := fun n ω ↦ by
    calc |linearScalarize lam (f ω (xRec n ω)) - maxScalarized (f ω) lam|
        ≤ |linearScalarize lam (f ω (xRec n ω))| + |maxScalarized (f ω) lam| := abs_sub _ _
      _ ≤ ‖lam‖ * ‖f ω (xRec n ω)‖ + ‖lam‖ * ‖f ω‖ :=
          add_le_add (abs_linearScalarize_le_mul_norm _ _) (abs_maxScalarized_le_mul_norm _ _)
      _ ≤ ‖lam‖ * ‖f ω‖ + ‖lam‖ * ‖f ω‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _)
            (norm_nonneg _)) le_rfl
      _ = 2 * ‖lam‖ * ‖f ω‖ := by ring
  constructor
  · have hlim := tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * ‖lam‖ * ‖f ω‖)
      (F := fun n ω ↦ |linearScalarize lam (f ω (xRec n ω)) - maxScalarized (f ω) lam|)
      (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (continuous_abs.measurable.comp ((hmeas_rec n).sub hmeas_max)).aestronglyMeasurable)
      hdom
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact hbound n ω)
      (by
        filter_upwards [hae] with ω hω
        simpa only [sub_self, abs_zero] using
          (hω.sub (tendsto_const_nhds (x := maxScalarized (f ω) lam))).abs)
    simpa only [integral_zero] using hlim
  · refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖lam‖ * ‖f ω‖)
      (F := fun n ω ↦ linearScalarize lam (f ω (xRec n ω)))
      (f := fun ω ↦ maxScalarized (f ω) lam)
      (fun n ↦ (hmeas_rec n).aestronglyMeasurable) (hnorm_int.const_mul ‖lam‖)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_linearScalarize_le_mul_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)))
      hae

end CoreFromConstSubLimitMean

/-! ### Full Uniform Convergence of C-MOKG-R (`thm:app-cmokg-r-unif-zero`) and Main Consistency
(`thm:consistency`, `thm:app-consistency`) -/

section MainTheorems

variable {X Ω : Type*} {M : ℕ}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [NeZero M] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Corollary `thm:app-cmokg-r-unif-zero`** (`paper.tex` lines 1458–1476): under C-MOKG with
i.i.d. random scalarizations whose distribution `ρ` assigns positive mass to every relative open
ball of the standard simplex, the full sequence `sup_{x ∈ X, m ∈ [M]} α_{C-MOKG}^n(x, m; λ, c)`
converges to `0` almost surely as `n → ∞` for every `λ ∈ Optimization.stdSimplex (Fin M)`. -/
theorem tendsto_supCmokgAt_zero_ae_of_random
    {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    {η : ℕ → ℝ}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    (hlam_meas : ∀ k, Measurable (lamSeq k))
    (hlam_law : ∀ k, HasLaw (lamSeq k) ρ P)
    (hlam_indep : iIndepFun lamSeq P)
    (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurRandom P f μ₀ K₀ σ c lamSeq εSeq xRule mRule η) :
    ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam)
        atTop (𝓝 0) := by
  have hsub := exists_subseq_tendsto_supCmokgAt_zero_ae hμ₀ hK₀ hc hf hgp hρ_supp hρ_pos
    hlam_meas hlam_law hlam_indep hε_meas hε_law hx hm hf_indep_lam hε_indep hsur
  have hconstK := const_sample_paths_limitCov hμ₀ hK₀ hc hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hsub
  have hconstF := const_sample_paths_sub_limitMean hf hgp hlam_meas hε_meas hx hm hconstK
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hc m
  have hcMin_le : ∀ m : Fin M, cMin ≤ c m := fun m ↦ Finset.inf'_le c (Finset.mem_univ m)
  intro lam _
  have hH_zero := tendsto_residUncertAt_zero_ae_of_const_sub_limitMean hμ₀ hK₀ hf hgp hlam_meas
    hε_meas hε_law hx hm hf_indep_lam hε_indep hconstF lam
  have hle_all : ∀ᵐ ω ∂P, ∀ n x m,
      c m * cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam ≤
        residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [mul_cmokgAt_le_residUncertAt_ae hf hgp hlam_meas hε_meas hx hm
        hε_law hf_indep_lam hε_indep hc n] with ω hω x m
      exact hω x m lam
  have hbdd_all : ∀ᵐ ω ∂P, ∀ n,
      BddAbove (Set.range fun p : X × Fin M ↦
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam) :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [bddAbove_range_cmokgAt_ae hf hgp hlam_meas hε_meas hx hm
        hε_law hf_indep_lam hε_indep hc n] with ω hω
      exact hω lam
  filter_upwards [hH_zero, hle_all, hbdd_all] with ω hHω hleω hbddω
  have hupper : Tendsto
      (fun n ↦ cMin⁻¹ * residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hHω.const_mul cMin⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n ↦ ?_) fun n ↦ ?_
  · let p₀ : X × Fin M := (Classical.arbitrary X, 0)
    have hnn : 0 ≤ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p₀.1 p₀.2 lam :=
      cmokgAt_nonneg hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω p₀.1 p₀.2 lam
    rw [supCmokgAt_def]
    exact hnn.trans (le_ciSup (hbddω n) p₀)
  · rw [supCmokgAt_def]
    refine ciSup_le fun ⟨x, m⟩ ↦ ?_
    have hcm_le := hleω n x m
    have hnn : 0 ≤ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam :=
      cmokgAt_nonneg hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω x m lam
    have hmul : cMin * cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam ≤
        residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam :=
      (mul_le_mul_of_nonneg_right (hcMin_le m) hnn).trans hcm_le
    calc cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam
        = cMin⁻¹ * (cMin * cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcMin_pos.ne', one_mul]
      _ ≤ cMin⁻¹ * residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hcMin_pos.le)

/-- **Main Theorem `thm:consistency` / `thm:app-consistency` (Random Scalarizations)** (`paper.tex`
lines 670–675, 1305–1310, 1478–1504): when selecting samples with C-MOKG using i.i.d. random
scalarizations, for every preference vector `λ ∈ Optimization.stdSimplex (Fin M)` and any
measurable sequence of posterior-mean maximizers `xRec n ω ∈ argmax_{x ∈ X} λ · μ_n(x)`,
`λ · f(xRec n) → max_{x ∈ X} λ · f(x)` both almost surely and in mean (`L¹` and expectation). -/
theorem consistency_cmokg_random
    {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    {η : ℕ → ℝ}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    (hlam_meas : ∀ k, Measurable (lamSeq k))
    (hlam_law : ∀ k, HasLaw (lamSeq k) ρ P)
    (hlam_indep : iIndepFun lamSeq P)
    (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurRandom P f μ₀ K₀ σ c lamSeq εSeq xRule mRule η) :
    ∀ lam ∈ Optimization.stdSimplex (Fin M),
      ∀ (xRec : ℕ → Ω → X), (∀ n, Measurable (xRec n)) →
      (∀ n, ∀ᵐ ω ∂P,
        IsRecMaximizer
          (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
          lam (xRec n ω)) →
      (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ linearScalarize lam (f ω (xRec n ω)))
          atTop (𝓝 (maxScalarized (f ω) lam))) ∧
      Tendsto
        (fun n ↦ ∫ ω, |linearScalarize lam (f ω (xRec n ω)) - maxScalarized (f ω) lam| ∂P)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ ∫ ω, linearScalarize lam (f ω (xRec n ω)) ∂P)
        atTop (𝓝 (∫ ω, maxScalarized (f ω) lam ∂P)) := by
  have hsub := exists_subseq_tendsto_supCmokgAt_zero_ae hμ₀ hK₀ hc hf hgp hρ_supp hρ_pos
    hlam_meas hlam_law hlam_indep hε_meas hε_law hx hm hf_indep_lam hε_indep hsur
  have hconstK := const_sample_paths_limitCov hμ₀ hK₀ hc hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hsub
  have hconstF := const_sample_paths_sub_limitMean hf hgp hlam_meas hε_meas hx hm hconstK
  intro lam _ xRec hxRec_meas hxRec
  have hae := consistency_ae_of_const_sub_limitMean hμ₀ hK₀ hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hconstF lam xRec hxRec
  have hL1 := consistency_L1_of_const_sub_limitMean hμ₀ hK₀ hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hconstF lam xRec hxRec_meas hxRec
  exact ⟨hae, hL1.1, hL1.2⟩

/-- **Main Theorem `thm:consistency` / `thm:app-consistency` (Expectation over Scalarizations)**
(`paper.tex` lines 670–675, 1305–1310, 1478–1504): when selecting samples with C-MOKG using
expectation over scalarizations, for every preference vector `λ ∈ Optimization.stdSimplex (Fin M)`
and any measurable sequence of posterior-mean maximizers `xRec n ω ∈ argmax_{x ∈ X} λ · μ_n(x)`,
`λ · f(xRec n) → max_{x ∈ X} λ · f(x)` both almost surely and in mean (`L¹` and expectation). -/
theorem consistency_cmokg_expectation
    {ρ : Measure (EuclideanSpace ℝ (Fin M))} [IsProbabilityMeasure ρ]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    {η : ℕ → ℝ}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    (hlam_meas : ∀ k, Measurable (lamSeq k))
    (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurExpectation P ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule η) :
    ∀ lam ∈ Optimization.stdSimplex (Fin M),
      ∀ (xRec : ℕ → Ω → X), (∀ n, Measurable (xRec n)) →
      (∀ n, ∀ᵐ ω ∂P,
        IsRecMaximizer
          (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
          lam (xRec n ω)) →
      (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ linearScalarize lam (f ω (xRec n ω)))
          atTop (𝓝 (maxScalarized (f ω) lam))) ∧
      Tendsto
        (fun n ↦ ∫ ω, |linearScalarize lam (f ω (xRec n ω)) - maxScalarized (f ω) lam| ∂P)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ ∫ ω, linearScalarize lam (f ω (xRec n ω)) ∂P)
        atTop (𝓝 (∫ ω, maxScalarized (f ω) lam ∂P)) := by
  have hsub : ∀ lam' ∈ Optimization.stdSimplex (Fin M), ∀ᵐ ω ∂P,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule (φ j) ω lam')
          atTop (𝓝 0) := fun lam' hlam' ↦ by
    filter_upwards [tendsto_supCmokgAt_zero_ae_of_expectation hμ₀ hK₀ hf hgp hc hρ_supp hρ_pos
      hlam_meas hε_meas hε_law hx hm hf_indep_lam hε_indep hsur hlam'] with ω hω
    exact ⟨id, strictMono_id, hω⟩
  have hconstK := const_sample_paths_limitCov hμ₀ hK₀ hc hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hsub
  have hconstF := const_sample_paths_sub_limitMean hf hgp hlam_meas hε_meas hx hm hconstK
  intro lam _ xRec hxRec_meas hxRec
  have hae := consistency_ae_of_const_sub_limitMean hμ₀ hK₀ hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hconstF lam xRec hxRec
  have hL1 := consistency_L1_of_const_sub_limitMean hμ₀ hK₀ hf hgp hlam_meas hε_meas hε_law hx hm
    hf_indep_lam hε_indep hconstF lam xRec hxRec_meas hxRec
  exact ⟨hae, hL1.1, hL1.2⟩

end MainTheorems

/-! ### End-to-End Instantiations on the Concrete Non-Vacuity Witness -/

section WitnessInstantiation

/-- First simplex vertex `e₀ = (1, 0) ∈ Δ₁`, selecting objective `0`. -/
def witLam0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private theorem witLam0_mem_stdSimplex : witLam0 ∈ Optimization.stdSimplex (Fin 2) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [witLam0]
  · simp [witLam0, Fin.sum_univ_two]

private theorem witPhi0_ge_witOne (x : witDomain) : witPhi0 witOne ≤ witPhi0 x := by
  rw [witPhi0_def, witPhi0_def, witOne_val]
  refine Real.exp_le_exp.mpr ?_
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  nlinarith

/-- Explicit measurable posterior-mean maximizer for `witLam0 = (1, 0)` on the concrete 2-objective
GP witness: recommends `witZero` when the posterior mean of objective `0` at `0` is nonnegative, and
`witOne` otherwise. -/
def witRecForLam0
    (xRule : ∀ n, Hist 2 n → witDomain) (mRule : ∀ n, Hist 2 n → Fin 2)
    (n : ℕ) (ω : witΩ) : witDomain :=
  if 0 ≤ (postMean 0 witCov witNoiseScale xRule mRule n
      (histVal witGP witLamSeq witEpsSeq xRule mRule n ω) witZero).ofLp 0 then
    witZero
  else
    witOne

private theorem postMean_postCov_diag_wit
    (xRule : ∀ n, Hist 2 n → witDomain) (mRule : ∀ n, Hist 2 n → Fin 2) :
    ∀ (n : ℕ) (h : Hist 2 n),
      (∃ a : ℝ, ∀ x : witDomain,
        (postMean 0 witCov witNoiseScale xRule mRule n h x).ofLp 0 = a * witPhi0 x) ∧
      (∃ v : ℝ, ∀ x x' : witDomain,
        postCov witCov witNoiseScale xRule mRule n h x x' 0 0 = v * witPhi0 x * witPhi0 x') ∧
      (∀ x x' : witDomain,
        postCov witCov witNoiseScale xRule mRule n h x x' 0 1 = 0) ∧
      (∀ x x' : witDomain,
        postCov witCov witNoiseScale xRule mRule n h x x' 1 0 = 0)
  | 0, h => by
    refine ⟨⟨0, fun x ↦ by simp [postMean_zero]⟩, ⟨1, fun x x' ↦ ?_⟩,
      fun x x' ↦ ?_, fun x x' ↦ ?_⟩
    · simp [postCov_zero, witCov_apply]
    · simp [postCov_zero, witCov_apply]
    · simp [postCov_zero, witCov_apply]
  | n + 1, (h, y) => by
    obtain ⟨⟨a, ha⟩, ⟨v, hv⟩, h01, h10⟩ := postMean_postCov_diag_wit xRule mRule n h
    set xq := xRule n h
    set mq := mRule n h
    set σ2 := (witNoiseScale mq) ^ 2
    set K := postCov witCov witNoiseScale xRule mRule n h
    set denom := K xq xq mq mq + σ2
    have hfin : mq = 0 ∨ mq = 1 := by
      rcases mq with ⟨k, hk⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> [left; right] <;> rfl
    rcases hfin with hmq | hmq
    · refine ⟨⟨a + (v * witPhi0 xq / denom) * (y - a * witPhi0 xq), fun x ↦ ?_⟩,
        ⟨v - v * v * witPhi0 xq * witPhi0 xq / denom, fun x x' ↦ ?_⟩,
        fun x x' ↦ ?_, fun x x' ↦ ?_⟩
      · rw [postMean_succ, gpStepMean_apply]
        change (postMean 0 witCov witNoiseScale xRule mRule n h x).ofLp 0 +
          (K x xq 0 mq / denom) *
            (y - (postMean 0 witCov witNoiseScale xRule mRule n h xq).ofLp mq) = _
        rw [hmq, ha x, ha xq, hv x xq]
        ring
      · rw [postCov_succ, gpStepCov_apply]
        change K x x' 0 0 - K x xq 0 mq * K xq x' mq 0 / denom = _
        rw [hmq, hv x x', hv x xq, hv xq x']
        ring
      · rw [postCov_succ, gpStepCov_apply]
        change K x x' 0 1 - K x xq 0 mq * K xq x' mq 1 / denom = 0
        rw [hmq, h01 x x', h01 xq x']
        ring
      · rw [postCov_succ, gpStepCov_apply]
        change K x x' 1 0 - K x xq 1 mq * K xq x' mq 0 / denom = 0
        rw [hmq, h10 x x', h10 x xq]
        ring
    · refine ⟨⟨a, fun x ↦ ?_⟩, ⟨v, fun x x' ↦ ?_⟩, fun x x' ↦ ?_, fun x x' ↦ ?_⟩
      · rw [postMean_succ, gpStepMean_apply]
        change (postMean 0 witCov witNoiseScale xRule mRule n h x).ofLp 0 +
          (K x xq 0 mq / denom) *
            (y - (postMean 0 witCov witNoiseScale xRule mRule n h xq).ofLp mq) = _
        rw [hmq, ha x, h01 x xq]
        ring
      · rw [postCov_succ, gpStepCov_apply]
        change K x x' 0 0 - K x xq 0 mq * K xq x' mq 0 / denom = _
        rw [hmq, hv x x', h01 x xq, h10 xq x']
        ring
      · rw [postCov_succ, gpStepCov_apply]
        change K x x' 0 1 - K x xq 0 mq * K xq x' mq 1 / denom = 0
        rw [hmq, h01 x x', h01 x xq]
        ring
      · rw [postCov_succ, gpStepCov_apply]
        change K x x' 1 0 - K x xq 1 mq * K xq x' mq 0 / denom = 0
        rw [hmq, h10 x x', h10 xq x']
        ring

private theorem measurable_postMean_postCov_diag_wit
    {xRule : ∀ n, Hist 2 n → witDomain} {mRule : ∀ n, Hist 2 n → Fin 2}
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) :
    ∀ n : ℕ,
      Measurable (fun h : Hist 2 n ↦
        (postMean 0 witCov witNoiseScale xRule mRule n h witZero).ofLp 0) ∧
      Measurable (fun h : Hist 2 n ↦
        postCov witCov witNoiseScale xRule mRule n h witZero witZero 0 0)
  | 0 => ⟨by simp [postMean_zero], by simp [postCov_zero]⟩
  | n + 1 => by
      obtain ⟨ihm, ihv⟩ := measurable_postMean_postCov_diag_wit hx hm n
      have h_a : ∀ h : Hist 2 n, ∀ x : witDomain,
          (postMean 0 witCov witNoiseScale xRule mRule n h x).ofLp 0 =
            (postMean 0 witCov witNoiseScale xRule mRule n h witZero).ofLp 0 * witPhi0 x := by
        intro h x
        obtain ⟨a, ha⟩ := (postMean_postCov_diag_wit xRule mRule n h).1
        rw [ha x, ha witZero, witPhi0_zero, mul_one]
      have h_v : ∀ h : Hist 2 n, ∀ x x' : witDomain,
          postCov witCov witNoiseScale xRule mRule n h x x' 0 0 =
            postCov witCov witNoiseScale xRule mRule n h witZero witZero 0 0 *
              witPhi0 x * witPhi0 x' := by
        intro h x x'
        obtain ⟨v, hv⟩ := (postMean_postCov_diag_wit xRule mRule n h).2.1
        rw [hv x x', hv witZero witZero, witPhi0_zero, mul_one, mul_one]
      have h_01 : ∀ h : Hist 2 n, ∀ x x' : witDomain,
          postCov witCov witNoiseScale xRule mRule n h x x' 0 1 = 0 := fun h x x' ↦
        (postMean_postCov_diag_wit xRule mRule n h).2.2.1 x x'
      have h_10 : ∀ h : Hist 2 n, ∀ x x' : witDomain,
          postCov witCov witNoiseScale xRule mRule n h x x' 1 0 = 0 := fun h x x' ↦
        (postMean_postCov_diag_wit xRule mRule n h).2.2.2 x x'
      have hm_a : Measurable fun p : Hist 2 (n + 1) ↦
          (postMean 0 witCov witNoiseScale xRule mRule n p.1 witZero).ofLp 0 :=
        ihm.comp measurable_fst
      have hm_v : Measurable fun p : Hist 2 (n + 1) ↦
          postCov witCov witNoiseScale xRule mRule n p.1 witZero witZero 0 0 :=
        ihv.comp measurable_fst
      have hm_phi : Measurable fun p : Hist 2 (n + 1) ↦ witPhi0 (xRule n p.1) :=
        continuous_witPhi0.measurable.comp ((hx n).comp measurable_fst)
      have hm_m : Measurable fun p : Hist 2 (n + 1) ↦ mRule n p.1 :=
        (hm n).comp measurable_fst
      have hm_set : MeasurableSet {p : Hist 2 (n + 1) | mRule n p.1 = 0} :=
        hm_m (MeasurableSet.singleton 0)
      have hfin_m : ∀ h : Hist 2 n, mRule n h = 0 ∨ mRule n h = 1 := fun h ↦ by
        rcases mRule n h with ⟨k, hk⟩
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      have heq_m : (fun p : Hist 2 (n + 1) ↦
            (postMean 0 witCov witNoiseScale xRule mRule (n + 1) p witZero).ofLp 0) =
          fun p ↦
            let a := (postMean 0 witCov witNoiseScale xRule mRule n p.1 witZero).ofLp 0
            let v := postCov witCov witNoiseScale xRule mRule n p.1 witZero witZero 0 0
            let φ := witPhi0 (xRule n p.1)
            if mRule n p.1 = 0 then
              a + (v * φ / (v * φ * φ + 1)) * (p.2 - a * φ)
            else a := by
        ext ⟨h, y⟩
        rw [postMean_succ, gpStepMean_apply]
        rcases hfin_m h with hmq | hmq
        · simp only [hmq, ↓reduceIte, witNoiseScale_apply, one_pow,
            h_v h witZero (xRule n h), h_v h (xRule n h) (xRule n h),
            h_a h (xRule n h), witPhi0_zero, mul_one]
        · have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [hmq, hne, ↓reduceIte,
            h_01 h witZero (xRule n h), zero_div, zero_mul, add_zero]
      have heq_v : (fun p : Hist 2 (n + 1) ↦
            postCov witCov witNoiseScale xRule mRule (n + 1) p witZero witZero 0 0) =
          fun p ↦
            let v := postCov witCov witNoiseScale xRule mRule n p.1 witZero witZero 0 0
            let φ := witPhi0 (xRule n p.1)
            if mRule n p.1 = 0 then
              v - v * v * φ * φ / (v * φ * φ + 1)
            else v := by
        ext ⟨h, y⟩
        rw [postCov_succ, gpStepCov_apply]
        rcases hfin_m h with hmq | hmq
        · simp only [hmq, ↓reduceIte, witNoiseScale_apply, one_pow,
            h_v h witZero (xRule n h), h_v h (xRule n h) witZero,
            h_v h (xRule n h) (xRule n h), witPhi0_zero, mul_one]
          ring
        · have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [hmq, hne, ↓reduceIte,
            h_01 h witZero (xRule n h), h_10 h (xRule n h) witZero,
            mul_zero, zero_div, sub_zero]
      constructor
      · rw [heq_m]
        refine Measurable.ite hm_set ?_ hm_a
        exact hm_a.add ((((hm_v.mul hm_phi).div
          (((hm_v.mul hm_phi).mul hm_phi).add measurable_const))).mul
            (measurable_snd.sub (hm_a.mul hm_phi)))
      · rw [heq_v]
        refine Measurable.ite hm_set ?_ hm_v
        exact hm_v.sub (((((hm_v.mul hm_v).mul hm_phi).mul hm_phi).div
          (((hm_v.mul hm_phi).mul hm_phi).add measurable_const)))

private theorem measurable_witRecForLam0
    {xRule : ∀ n, Hist 2 n → witDomain} {mRule : ∀ n, Hist 2 n → Fin 2}
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) (n : ℕ) :
    Measurable (witRecForLam0 xRule mRule n) := by
  have hmeas_val : Measurable fun ω ↦
      (postMean 0 witCov witNoiseScale xRule mRule n
        (histVal witGP witLamSeq witEpsSeq xRule mRule n ω) witZero).ofLp 0 :=
    (measurable_postMean_postCov_diag_wit hx hm n).1.comp
      (measurable_histVal measurable_witGP measurable_witLamSeq measurable_witEpsSeq hx hm n)
  exact measurable_const.ite (measurableSet_le measurable_const hmeas_val) measurable_const

private theorem isRecMaximizer_witRecForLam0_of_prop
    {xRule : ∀ n, Hist 2 n → witDomain} {mRule : ∀ n, Hist 2 n → Fin 2}
    (n : ℕ) (ω : witΩ)
    (hprop : ∃ a : ℝ, ∀ x : witDomain,
      (postMean 0 witCov witNoiseScale xRule mRule n
        (histVal witGP witLamSeq witEpsSeq xRule mRule n ω) x).ofLp 0 = a * witPhi0 x) :
    IsRecMaximizer
      (postMean 0 witCov witNoiseScale xRule mRule n
        (histVal witGP witLamSeq witEpsSeq xRule mRule n ω))
      witLam0 (witRecForLam0 xRule mRule n ω) := by
  obtain ⟨a, ha⟩ := hprop
  let μn := postMeanCont (μ₀ := (0 : witDomain → EuclideanSpace ℝ (Fin 2)))
    continuous_const continuous_witCov witNoiseScale xRule mRule n
    (histVal witGP witLamSeq witEpsSeq xRule mRule n ω)
  have hfn : (⇑μn : witDomain → EuclideanSpace ℝ (Fin 2)) =
      postMean 0 witCov witNoiseScale xRule mRule n
        (histVal witGP witLamSeq witEpsSeq xRule mRule n ω) :=
    funext fun y ↦ postMeanCont_apply continuous_const continuous_witCov witNoiseScale xRule mRule
      n _ y
  have hscal : ∀ x : witDomain, linearScalarize witLam0 (μn x) = a * witPhi0 x := fun x ↦ by
    rw [hfn, linearScalarize_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [witLam0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, mul_zero, add_zero, mul_one, ha x]
  have ha0 : (postMean 0 witCov witNoiseScale xRule mRule n
      (histVal witGP witLamSeq witEpsSeq xRule mRule n ω) witZero).ofLp 0 = a := by
    rw [ha witZero, witPhi0_zero, mul_one]
  rw [isRecMaximizer_iff, ← hfn]
  refine le_antisymm (le_maxScalarized μn witLam0 _) ?_
  rw [maxScalarized_le_iff]
  intro x
  rw [hscal x, hscal (witRecForLam0 xRule mRule n ω)]
  dsimp only [witRecForLam0]
  rw [ha0]
  split_ifs with hnn
  · rw [witPhi0_zero, mul_one]
    exact mul_le_of_le_one_right hnn (witPhi0_le_one x)
  · push Not at hnn
    exact mul_le_mul_of_nonpos_left (witPhi0_ge_witOne x) hnn.le

/-- End-to-end instantiation of `tendsto_supCmokgAt_zero_ae_of_random` and
`consistency_cmokg_random` on the concrete 2-objective continuous-path GP witness in `Witness.lean`
with heterogeneous costs `c = (1, 10)`, unit observation noise, and uniform simplex preference
measure `errRho`, for arbitrary `λ ∈ Δ₁` and measurable recommendation maximizers. -/
theorem witModel_consistency_random
    {lam : EuclideanSpace ℝ (Fin 2)} (hlam : lam ∈ Optimization.stdSimplex (Fin 2))
    (xRec : ℕ → witΩ → witDomain) (hxRec_meas : ∀ n, Measurable (xRec n))
    (hxRec : ∀ n, ∀ᵐ ω ∂witP,
      IsRecMaximizer
        (postMean 0 witCov witNoiseScale witXRuleRand witMRuleRand n
          (histVal witGP witLamSeq witEpsSeq witXRuleRand witMRuleRand n ω))
        lam (xRec n ω)) :
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleRand witMRuleRand n ω lam) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ linearScalarize lam (witGP ω (xRec n ω)))
        atTop (𝓝 (maxScalarized (witGP ω) lam))) ∧
    Tendsto
      (fun n ↦ ∫ ω, |linearScalarize lam (witGP ω (xRec n ω)) - maxScalarized (witGP ω) lam| ∂witP)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure witP := witP_isProbabilityMeasure
  have hsup := tendsto_supCmokgAt_zero_ae_of_random (ρ := errRho)
    continuous_const continuous_witCov witCost_pos measurable_witGP
    witGP_isMeanCovMultiGaussianProcess errRho_ae_mem_stdSimplex errRho_ball_inter_stdSimplex_pos
    measurable_witLamSeq hasLaw_witLamSeq iIndepFun_witLamSeq measurable_witEpsSeq hasLaw_witEpsSeq
    measurable_witXRuleRand measurable_witMRuleRand witGP_indepFun_witLamSeq
    (indepFun_histVal_witGP_witEpsSeq measurable_witXRuleRand measurable_witMRuleRand)
    isQuasiSurRandom_witRand lam hlam
  have hcons := consistency_cmokg_random (ρ := errRho)
    continuous_const continuous_witCov witCost_pos measurable_witGP
    witGP_isMeanCovMultiGaussianProcess errRho_ae_mem_stdSimplex errRho_ball_inter_stdSimplex_pos
    measurable_witLamSeq hasLaw_witLamSeq iIndepFun_witLamSeq measurable_witEpsSeq hasLaw_witEpsSeq
    measurable_witXRuleRand measurable_witMRuleRand witGP_indepFun_witLamSeq
    (indepFun_histVal_witGP_witEpsSeq measurable_witXRuleRand measurable_witMRuleRand)
    isQuasiSurRandom_witRand lam hlam xRec hxRec_meas hxRec
  exact ⟨hsup, hcons.1, hcons.2.1⟩

/-- Zero-hypothesis end-to-end instantiation of `tendsto_supCmokgAt_zero_ae_of_random` and
`consistency_cmokg_random` at `witLam0 = (1, 0) ∈ Δ₁` using the explicit measurable recommendation
rule `witRecForLam0`, demonstrating joint intended-domain non-vacuity with no uninstantiated
binders. -/
theorem witModel_consistency_random_at_lam0 :
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleRand witMRuleRand n ω witLam0) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ linearScalarize witLam0
        (witGP ω (witRecForLam0 witXRuleRand witMRuleRand n ω)))
        atTop (𝓝 (maxScalarized (witGP ω) witLam0))) ∧
    Tendsto
      (fun n ↦ ∫ ω,
        |linearScalarize witLam0 (witGP ω (witRecForLam0 witXRuleRand witMRuleRand n ω)) -
          maxScalarized (witGP ω) witLam0| ∂witP)
      atTop (𝓝 0) :=
  witModel_consistency_random witLam0_mem_stdSimplex
    (witRecForLam0 witXRuleRand witMRuleRand)
    (measurable_witRecForLam0 measurable_witXRuleRand measurable_witMRuleRand)
    (fun n ↦ ae_of_all _ fun ω ↦ isRecMaximizer_witRecForLam0_of_prop n ω
      (postMean_postCov_diag_wit witXRuleRand witMRuleRand n _).1)

/-- End-to-end instantiation of `tendsto_supCmokgAt_zero_ae_of_expectation` and
`consistency_cmokg_expectation` on the concrete 2-objective continuous-path GP witness in
`Witness.lean` with heterogeneous costs `c = (1, 10)`, unit observation noise, and uniform simplex
preference measure `errRho`, for arbitrary `λ ∈ Δ₁` and measurable recommendation maximizers. -/
theorem witModel_consistency_expectation
    {lam : EuclideanSpace ℝ (Fin 2)} (hlam : lam ∈ Optimization.stdSimplex (Fin 2))
    (xRec : ℕ → witΩ → witDomain) (hxRec_meas : ∀ n, Measurable (xRec n))
    (hxRec : ∀ n, ∀ᵐ ω ∂witP,
      IsRecMaximizer
        (postMean 0 witCov witNoiseScale witXRuleExp witMRuleExp n
          (histVal witGP witLamSeq witEpsSeq witXRuleExp witMRuleExp n ω))
        lam (xRec n ω)) :
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleExp witMRuleExp n ω lam) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ linearScalarize lam (witGP ω (xRec n ω)))
        atTop (𝓝 (maxScalarized (witGP ω) lam))) ∧
    Tendsto
      (fun n ↦ ∫ ω, |linearScalarize lam (witGP ω (xRec n ω)) - maxScalarized (witGP ω) lam| ∂witP)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure witP := witP_isProbabilityMeasure
  have : IsProbabilityMeasure errRho := errRho_isProbabilityMeasure
  have hsup := tendsto_supCmokgAt_zero_ae_of_expectation (ρ := errRho)
    continuous_const continuous_witCov measurable_witGP witGP_isMeanCovMultiGaussianProcess
    witCost_pos errRho_ae_mem_stdSimplex errRho_ball_inter_stdSimplex_pos
    measurable_witLamSeq measurable_witEpsSeq hasLaw_witEpsSeq
    measurable_witXRuleExp measurable_witMRuleExp witGP_indepFun_witLamSeq
    (indepFun_histVal_witGP_witEpsSeq measurable_witXRuleExp measurable_witMRuleExp)
    isQuasiSurExpectation_witExp hlam
  have hcons := consistency_cmokg_expectation (ρ := errRho)
    continuous_const continuous_witCov witCost_pos measurable_witGP
    witGP_isMeanCovMultiGaussianProcess errRho_ae_mem_stdSimplex errRho_ball_inter_stdSimplex_pos
    measurable_witLamSeq measurable_witEpsSeq hasLaw_witEpsSeq
    measurable_witXRuleExp measurable_witMRuleExp witGP_indepFun_witLamSeq
    (indepFun_histVal_witGP_witEpsSeq measurable_witXRuleExp measurable_witMRuleExp)
    isQuasiSurExpectation_witExp lam hlam xRec hxRec_meas hxRec
  exact ⟨hsup, hcons.1, hcons.2.1⟩

/-- Zero-hypothesis end-to-end instantiation of `tendsto_supCmokgAt_zero_ae_of_expectation` and
`consistency_cmokg_expectation` at `witLam0 = (1, 0) ∈ Δ₁` using the explicit measurable
recommendation rule `witRecForLam0`, demonstrating joint intended-domain non-vacuity with no
uninstantiated binders. -/
theorem witModel_consistency_expectation_at_lam0 :
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleExp witMRuleExp n ω witLam0) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂witP,
      Tendsto (fun n ↦ linearScalarize witLam0
        (witGP ω (witRecForLam0 witXRuleExp witMRuleExp n ω)))
        atTop (𝓝 (maxScalarized (witGP ω) witLam0))) ∧
    Tendsto
      (fun n ↦ ∫ ω,
        |linearScalarize witLam0 (witGP ω (witRecForLam0 witXRuleExp witMRuleExp n ω)) -
          maxScalarized (witGP ω) witLam0| ∂witP)
      atTop (𝓝 0) :=
  witModel_consistency_expectation witLam0_mem_stdSimplex
    (witRecForLam0 witXRuleExp witMRuleExp)
    (measurable_witRecForLam0 measurable_witXRuleExp measurable_witMRuleExp)
    (fun n ↦ ae_of_all _ fun ω ↦ isRecMaximizer_witRecForLam0_of_prop n ω
      (postMean_postCov_diag_wit witXRuleExp witMRuleExp n _).1)

/-- End-to-end instantiation of Theorem A.1 (`exists_subseq_tendsto_supCmokgAt_zero_ae`,
`liminf_ofReal_supCmokgAt_zero_ae`, and `liminf_supCmokgAt_zero_ae`) for arbitrary `λ ∈ Δ₁` on
the concrete 2-objective continuous-path GP witness in `Witness.lean`. -/
theorem witModel_liminf_supCmokgAt_zero
    {lam : EuclideanSpace ℝ (Fin 2)} (hlam : lam ∈ Optimization.stdSimplex (Fin 2)) :
    (∀ᵐ ω ∂witP,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
          witXRuleRand witMRuleRand (φ j) ω lam) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂witP,
      Filter.liminf
        (fun n ↦ ENNReal.ofReal (supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq
          witEpsSeq witXRuleRand witMRuleRand n ω lam))
        atTop = 0) ∧
    (∀ᵐ ω ∂witP,
      Filter.liminf
        (fun n ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
          witXRuleRand witMRuleRand n ω lam)
        atTop = 0) := by
  have : IsProbabilityMeasure witP := witP_isProbabilityMeasure
  have hsub := exists_subseq_tendsto_supCmokgAt_zero_ae (ρ := errRho)
    continuous_const continuous_witCov witCost_pos measurable_witGP
    witGP_isMeanCovMultiGaussianProcess errRho_ae_mem_stdSimplex errRho_ball_inter_stdSimplex_pos
    measurable_witLamSeq hasLaw_witLamSeq iIndepFun_witLamSeq measurable_witEpsSeq hasLaw_witEpsSeq
    measurable_witXRuleRand measurable_witMRuleRand witGP_indepFun_witLamSeq
    (indepFun_histVal_witGP_witEpsSeq measurable_witXRuleRand measurable_witMRuleRand)
    isQuasiSurRandom_witRand lam hlam
  have hlim_enn := liminf_ofReal_supCmokgAt_zero_ae (ρ := errRho)
    continuous_const continuous_witCov witCost_pos measurable_witGP
    witGP_isMeanCovMultiGaussianProcess errRho_ae_mem_stdSimplex errRho_ball_inter_stdSimplex_pos
    measurable_witLamSeq hasLaw_witLamSeq iIndepFun_witLamSeq measurable_witEpsSeq hasLaw_witEpsSeq
    measurable_witXRuleRand measurable_witMRuleRand witGP_indepFun_witLamSeq
    (indepFun_histVal_witGP_witEpsSeq measurable_witXRuleRand measurable_witMRuleRand)
    isQuasiSurRandom_witRand lam hlam
  have hlim := liminf_supCmokgAt_zero_ae (ρ := errRho)
    continuous_const continuous_witCov witCost_pos measurable_witGP
    witGP_isMeanCovMultiGaussianProcess errRho_ae_mem_stdSimplex errRho_ball_inter_stdSimplex_pos
    measurable_witLamSeq hasLaw_witLamSeq iIndepFun_witLamSeq measurable_witEpsSeq hasLaw_witEpsSeq
    measurable_witXRuleRand measurable_witMRuleRand witGP_indepFun_witLamSeq
    (indepFun_histVal_witGP_witEpsSeq measurable_witXRuleRand measurable_witMRuleRand)
    isQuasiSurRandom_witRand lam hlam
  exact ⟨hsub, hlim_enn, hlim⟩

/-- Zero-hypothesis end-to-end instantiation of Theorem A.1
(`exists_subseq_tendsto_supCmokgAt_zero_ae`, `liminf_ofReal_supCmokgAt_zero_ae`, and
`liminf_supCmokgAt_zero_ae`) at `witLam0 = (1, 0) ∈ Δ₁` on the concrete 2-objective continuous-path
GP witness in `Witness.lean`. -/
theorem witModel_liminf_supCmokgAt_zero_at_lam0 :
    (∀ᵐ ω ∂witP,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
          witXRuleRand witMRuleRand (φ j) ω witLam0) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂witP,
      Filter.liminf
        (fun n ↦ ENNReal.ofReal (supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq
          witEpsSeq witXRuleRand witMRuleRand n ω witLam0))
        atTop = 0) ∧
    (∀ᵐ ω ∂witP,
      Filter.liminf
        (fun n ↦ supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
          witXRuleRand witMRuleRand n ω witLam0)
        atTop = 0) :=
  witModel_liminf_supCmokgAt_zero witLam0_mem_stdSimplex

end WitnessInstantiation

end Papers.arxiv_2302_01310
