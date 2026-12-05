module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06552.EstimatingEquations
public import Papers.arxiv_2307_06552.Independence
public import Papers.arxiv_2307_06552.OptimalIntervention
public import Papers.arxiv_2307_06552.UniformLLN

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Consistency of LAGO Parameter and Optimal Intervention Estimators

This module formalizes the consistency theory for Learn-As-you-GO (LAGO) generalized linear
models and constrained optimal intervention packages from Bing, Spiegelman, Nevo, and Lok
(`arXiv:2307.06552v1`):

1. **Sample-Size Divergence & Stage-Wise Max-Norm Intervention Convergence**: divergence of
   center-stage sample sizes `N n k j → ∞` from `totalSampleSize J (N n) → ∞` and positive
   limiting proportions `α k j > 0` (`tendsto_natCast_of_ratio_pos`), actual-intervention
   convergence (`tendsto_measureReal_actualIntervention_dist_ge`), and stage-wise maximum-norm
   intervention convergence across all centers (`sup_glm_condition_multi`, `sup_glm_condition`).
2. **Uniform Convergence of $K$-Stage and $2$-Stage LAGO Estimating Equations**: combining full
   patient-level mutual independence (`iIndepFun_all_errors`) with the uniform law of large
   numbers (`tendsto_measureReal_sSup_estimatingEq_ge`) to prove
   `sup_{β ∈ B} ‖U_K^{(g)}(β) - u_K^{(g)}(β)‖ →_P 0` (`tendsto_measureReal_sSup_lagoEstEq_ge`,
   `tendsto_measureReal_sSup_lagoEstEq2_ge`).
3. **Compact Z-Estimator Consistency & Plug-In Optimal Intervention Consistency**: van der Vaart's
   compact Z-estimator consistency theorem (`tendsto_measureReal_dist_ge_of_tendsto_sSup_zero`),
   general $K$-stage and $2$-stage LAGO parameter consistency (`lago_consistency_general_multi`,
   `lago_consistency_fullRank_multi`, `lago_consistency_general`, `lago_consistency_fullRank2`),
   the log-link specialization (`lago_consistency_logLink`), and consistency in probability of
   both closed-form and general constrained optimal intervention estimators
   (`lago_optimalIntervention_consistency_greedy2D`,
   `lago_optimalIntervention_consistency_general`).

## Main declarations

* `Papers.arxiv_2307_06552.tendsto_natCast_of_ratio_pos`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_actualIntervention_dist_ge`,
  `Papers.arxiv_2307_06552.sup_glm_condition_multi`,
  `Papers.arxiv_2307_06552.sup_glm_condition`: stage-wise sample-size divergence and
  uniform center-wise intervention convergence in probability.
* `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_lagoEstEq_ge`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_lagoEstEq2_ge`: uniform convergence in
  probability of $K$-stage and $2$-stage LAGO estimating equations on compact parameter sets.
* `Papers.arxiv_2307_06552.tendsto_measureReal_dist_ge_of_tendsto_sSup_zero`,
  `Papers.arxiv_2307_06552.lago_consistency_general_multi`,
  `Papers.arxiv_2307_06552.lago_consistency_fullRank_multi`,
  `Papers.arxiv_2307_06552.lago_consistency_general`,
  `Papers.arxiv_2307_06552.lago_consistency_fullRank2`,
  `Papers.arxiv_2307_06552.lago_consistency_logLink`: consistency in probability of $\hat{\beta}$
  for general and log link functions in $2$-stage and $K$-stage LAGO trials.
* `Papers.arxiv_2307_06552.lago_optimalIntervention_consistency_greedy2D`,
  `Papers.arxiv_2307_06552.lago_optimalIntervention_consistency_general`: consistency in
  probability of the plug-in optimal intervention estimator $\hat{x}^{\mathrm{opt}}$.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{setting}`, eq. `(\ref{aim})`, Remark `\ref{remark}`, and Section `\ref{est beta}`:
  `lago_optimalIntervention_consistency_greedy2D`,
  `lago_optimalIntervention_consistency_general`.
* Section `\ref{GLM}`, Theorem `\ref{GLM_consistency_general}`, eq. `(\ref{consistency_main_body})`,
  and Appendix `\ref{consistency_appendix_generallink}`, eq. `(\ref{general_5.9_cond1})`:
  `tendsto_measureReal_sSup_lagoEstEq2_ge`, `tendsto_measureReal_dist_ge_of_tendsto_sSup_zero`,
  `lago_consistency_general`, `lago_consistency_fullRank2`.
* Appendix `\ref{an_appendix_generallink}`, Lemma `\ref{sup_glm_condition}`:
  `sup_glm_condition`.
* Appendix `\ref{consistency_appendix_loglink}`: `lago_consistency_logLink`.
* Appendix `\ref{K>2}`, Lemma `\ref{K>3_sup_glm_condition}` and Theorem `\ref{K>2 thm}`:
  `sup_glm_condition_multi`, `tendsto_measureReal_sSup_lagoEstEq_ge`,
  `lago_consistency_general_multi`, `lago_consistency_fullRank_multi`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. Sample-Size Divergence and Stage-Wise Intervention Convergence -/

section StageInterventionConvergence

/-- If the total sample size tends to infinity along `l` and `N n / totalN n → α > 0`, then
`N n` tends to infinity along `l`. -/
theorem tendsto_natCast_of_ratio_pos {κ : Type*} {l : Filter κ}
    {N totalN : κ → ℕ} {α : ℝ} (hα : 0 < α)
    (htot : Tendsto (fun n ↦ (totalN n : ℝ)) l atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / (totalN n : ℝ)) l (𝓝 α)) :
    Tendsto N l atTop := by
  rw [tendsto_atTop]
  intro b
  have hα2 : 0 < α / 2 := half_pos hα
  let C : ℝ := max ((b : ℝ) / (α / 2)) 1
  have hEvTot : ∀ᶠ n in l, C ≤ (totalN n : ℝ) := tendsto_atTop.mp htot C
  have hEvRatio : ∀ᶠ n in l, dist ((N n : ℝ) / (totalN n : ℝ)) α < α / 2 :=
    Metric.tendsto_nhds.mp hratio (α / 2) hα2
  filter_upwards [hEvTot, hEvRatio] with n hnTot hnRatio
  have hTotPos : (0 : ℝ) < (totalN n : ℝ) :=
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hnTot)
  rw [Real.dist_eq, abs_lt] at hnRatio
  have hRatioGe : α / 2 ≤ (N n : ℝ) / (totalN n : ℝ) := by linarith
  have hTotGe : (b : ℝ) / (α / 2) ≤ (totalN n : ℝ) := (le_max_left _ _).trans hnTot
  have hCastGe : (b : ℝ) ≤ (N n : ℝ) := by
    calc (b : ℝ)
        = (α / 2) * ((b : ℝ) / (α / 2)) := (mul_div_cancel₀ (b : ℝ) hα2.ne').symm
      _ ≤ ((N n : ℝ) / (totalN n : ℝ)) * (totalN n : ℝ) :=
          mul_le_mul hRatioGe hTotGe (div_nonneg (Nat.cast_nonneg b) hα2.le)
            (div_nonneg (Nat.cast_nonneg (N n)) (Nat.cast_nonneg (totalN n)))
      _ = (N n : ℝ) := div_mul_cancel₀ (N n : ℝ) hTotPos.ne'
  exact Nat.cast_le.mp hCastGe

/-- Convergence in probability of a center's actual intervention `hAdh (X_rec n ω)` to
`hAdh xLim` when `X_rec n →_P xLim` and `hAdh` is continuous at `xLim`. -/
theorem tendsto_measureReal_actualIntervention_dist_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {p : ℕ} (X_rec : ∀ n, Ω n → EuclideanSpace ℝ (Fin p))
    (xLim : EuclideanSpace ℝ (Fin p))
    (hAdh : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hX : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n ω) xLim}) l (𝓝 0))
    (hCont : ContinuousAt hAdh xLim) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ dist (hAdh (X_rec n ω)) (hAdh xLim)}) l (𝓝 0) :=
  tendsto_measureReal_dist_ge_of_continuousAt hX hCont

/-- **$K$-stage uniform center-wise intervention convergence in probability**
(Lemma `\ref{K>3_sup_glm_condition}`): for any stage `k`, if each center's recommended
intervention converges in probability to `xLim k j` and `hAdh k j` is continuous at `xLim k j`,
then the maximum norm error across all centers in stage `k` converges in probability to `0`. -/
theorem sup_glm_condition_multi
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {K p : ℕ} {J : Fin K → ℕ}
    (X_rec : ∀ n (k : Fin K), Fin (J k) → Ω n → EuclideanSpace ℝ (Fin p))
    (xLim : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hAdh : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hX : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k j ω) (xLim k j)}) l (𝓝 0))
    (hCont : ∀ k j, ContinuousAt (hAdh k j) (xLim k j)) (k : Fin K) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ Finset.univ.fold max 0 fun j : Fin (J k) ↦
        ‖hAdh k j (X_rec n k j ω) - hAdh k j (xLim k j)‖}) l (𝓝 0) := by
  simpa only [← dist_eq_norm] using
    tendsto_measureReal_sup_dist_ge (fun n j ω ↦ X_rec n k j ω) (xLim k) (hAdh k)
      (hX k) (hCont k)

/-- **Two-stage uniform stage-2 intervention convergence in probability**
(Lemma `\ref{sup_glm_condition}`): if each stage-2 center's recommended intervention
`X₂ n j` converges in probability to `x₂ j` and `hAdh₂ j` is continuous at `x₂ j`, then
`max_{j} ‖hAdh₂ j (X₂ n j ω) - hAdh₂ j (x₂ j)‖` converges in probability to `0`. -/
theorem sup_glm_condition
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {p J₂ : ℕ}
    (X₂ : ∀ n, Fin J₂ → Ω n → EuclideanSpace ℝ (Fin p))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hX₂ : ∀ j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n j ω) (x₂ j)}) l (𝓝 0))
    (hCont₂ : ∀ j, ContinuousAt (hAdh₂ j) (x₂ j)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ Finset.univ.fold max 0 fun j : Fin J₂ ↦
        ‖hAdh₂ j (X₂ n j ω) - hAdh₂ j (x₂ j)‖}) l (𝓝 0) := by
  simpa only [← dist_eq_norm] using
    tendsto_measureReal_sup_dist_ge X₂ x₂ hAdh₂ hX₂ hCont₂

end StageInterventionConvergence

/-! ### 2. Uniform Convergence of LAGO Estimating Equations -/

section UniformEstimatingEquations

/-- **Uniform convergence in probability of $K$-stage LAGO estimating equations**: under the LAGO
GLM outcome equation, conditional stage independence, invariant center-specific mean-zero
bounded error laws, positive limiting sample-size proportions `α k j > 0`, and convergence in
probability of stage-wise recommended interventions with continuous adherence maps,
`sup_{β ∈ B} ‖U_K^{(g)}(β) - u_K^{(g)}(β)‖ →_P 0` on any compact parameter set `B`. -/
theorem tendsto_measureReal_sSup_lagoEstEq_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N : κ → (k : Fin K) → Fin (J k) → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) l atTop)
    (α : (k : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j)
    (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ))
      l (𝓝 (α k j)))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hX_conv : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0))
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              ε n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω)
        inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K)
      (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s)
    (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hY_eq : ∀ n k j i ω,
      Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦
        ‖lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
            (fun k j i ↦ Y n k j i ω) β.1 -
          lagoLimitEq h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar β.1‖) '' Set.univ)})
      l (𝓝 0) := by
  let φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q) :=
    glmScoreFactor h
  let ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q) :=
    fun a z₀ β ↦ glmObsScore h a z₀ (glmMean h a z₀ βStar) β
  have hφ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦ φ x.1.1 x.1.2 x.2) :=
    continuous_glmScoreFactor hh
  have hψ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦ ψ x.1.1 x.1.2 x.2) := by
    have hMean1 : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦ glmMean h x.1.1 x.1.2 βStar) :=
      (continuous_glmMean hh.continuous).comp (continuous_fst.prodMk continuous_const)
    have hMean2 : Continuous (fun x :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          EuclideanSpace ℝ (ParamIdx p q) ↦ glmMean h x.1.1 x.1.2 x.2) :=
      continuous_glmMean hh.continuous
    dsimp only [ψ, glmObsScore_def]
    exact (hMean1.sub hMean2).smul hφ
  let totalN : κ → ℕ := fun n ↦ totalSampleSize J (N n)
  have htotalN : ∀ n k j, N n k j ≤ totalN n := fun n k j ↦ by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin (J k'), N n k' j')
      (fun k' _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    exact Finset.single_le_sum (f := fun j' ↦ N n k j') (fun j' _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  have hN : ∀ k j, Tendsto (fun n ↦ N n k j) l atTop := fun k j ↦
    tendsto_natCast_of_ratio_pos (hα_pos k j) htot (hRatio k j)
  let A : ∀ n (k : Fin K), Fin (J k) → Ω n → EuclideanSpace ℝ (Fin p) :=
    fun n k j ω ↦ hAdh k j (X_rec n k ω j)
  let aLim : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin p) :=
    fun k j ↦ hAdh k j (xLim k j)
  have hA : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (A n k j ω) (aLim k j)}) l (𝓝 0) :=
    fun k j ↦ tendsto_measureReal_actualIntervention_dist_ge
      (fun n ω ↦ X_rec n k ω j) (xLim k j) (hAdh k j) (hX_conv k j)
      (hhAdh_cont k j).continuousAt
  have hAllErr : ∀ n,
      iIndepFun (fun idx : (Σ k : Fin K, Σ j : Fin (J k), Fin (N n k j)) ↦
        ε n idx.1 idx.2.1 idx.2.2) (P n) ∧
      ∀ (k : Fin K) (j : Fin (J k)) (i : Fin (N n k j)),
        Measure.map (ε n k j i) (P n) = ν_center k j := by
    intro n
    refine iIndepFun_all_errors J (N n) (X_rec n) (hX_meas n)
      (fun k x j ↦ hAdh k j (x j))
      (fun k ↦ measurable_pi_iff.mpr fun j ↦
        (hhAdh_cont k j).measurable.comp (measurable_pi_apply j))
      (ε n) (hε_meas n) ν_center (hCI n) (hCondLaw n)
  have hε_indep : ∀ n k j, iIndepFun (ε n k j) (P n) := fun n k j ↦ by
    have hinj : Function.Injective (fun i : Fin (N n k j) ↦
        (⟨k, j, i⟩ : Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j'))) :=
      fun i₁ i₂ h ↦ by cases h; rfl
    exact (hAllErr n).1.precomp
      (g := fun i : Fin (N n k j) ↦
        (⟨k, j, i⟩ : Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j'))) hinj
  have hε_mean : ∀ n k j i, ∫ ω, ε n k j i ω ∂(P n) = 0 := fun n k j i ↦ by
    have hMap : Measure.map (ε n k j i) (P n) = ν_center k j := (hAllErr n).2 k j i
    calc ∫ ω, ε n k j i ω ∂(P n)
        = ∫ e, e ∂(Measure.map (ε n k j i) (P n)) :=
          (integral_map (hε_meas n k j i).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ e, e ∂(ν_center k j) := by rw [hMap]
      _ = 0 := hν_mean k j
  have hMain := tendsto_measureReal_sSup_estimatingEq_ge
    φ hφ ψ hψ hB N totalN htotalN hN α hRatio z A aLim hA ε hε_meas hε_indep hε_mean hε_bdd
  intro δ hδ
  refine (hMain δ hδ).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  refine iff_of_eq (congrArg (fun x ↦ δ ≤ x) (congrArg sSup (congrArg (· '' Set.univ) ?_)))
  ext ⟨β, _⟩
  congr 1
  simp only [lagoEstEq_def, lagoLimitEq_def, one_div, totalN, A, aLim, φ, ψ]
  have hTermEq : ∀ k : Fin K, ∀ j : Fin (J k),
      (∑ i : Fin (N n k j), glmObsScore h (hAdh k j (X_rec n k ω j)) (z k j)
        (Y n k j i ω) β) =
      (∑ i : Fin (N n k j),
        ε n k j i ω • glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β) +
      (N n k j : ℝ) •
        glmObsScore h (hAdh k j (X_rec n k ω j)) (z k j)
          (glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar) β := by
    intro k j
    have hpt : ∀ i : Fin (N n k j),
        glmObsScore h (hAdh k j (X_rec n k ω j)) (z k j) (Y n k j i ω) β =
        ε n k j i ω • glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) β +
        glmObsScore h (hAdh k j (X_rec n k ω j)) (z k j)
          (glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar) β := fun i ↦ by
      rw [hY_eq n k j i ω, glmObsScore_def, glmObsScore_def]
      rw [show glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω -
          glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β =
          ε n k j i ω + (glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
          glmMean h (hAdh k j (X_rec n k ω j)) (z k j) β) by ring, add_smul]
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul (R := ℝ)]
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hTermEq k j]
  simp only [Finset.sum_add_distrib, smul_add]

/-- **Two-stage uniform convergence in probability of LAGO estimating equations**
(eq. `(\ref{consistency_main_body})` and eq. `(\ref{general_5.9_cond1})`): specialization of
`tendsto_measureReal_sSup_lagoEstEq_ge` to $K = 2$ stages. -/
theorem tendsto_measureReal_sSup_lagoEstEq2_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q J₁ J₂ : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : κ → Fin J₁ → ℕ) (N₂ : κ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) l atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → (Fin J₂ → EuclideanSpace ℝ (Fin p)))
    (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)}) l (𝓝 0))
    (ε₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (ε₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i))
    (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    {C_err : ℝ}
    (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (hCI : ∀ n, CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n))
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω)
        inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)),
      MeasurableSet s →
        (P n).real ((fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) =
          (Measure.pi (fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j : Fin J₂, Fin (N₂ n j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap
            (X₂ n)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ ν₂ r.1)).real s)
    (Y₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω,
      Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦
        ‖lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
            (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
            (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) β.1 -
          lagoLimitEq2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j))
            (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar β.1‖) '' Set.univ)})
      l (𝓝 0) := by
  let J_two : Fin 2 → ℕ
    | ⟨0, _⟩ => J₁
    | ⟨1, _⟩ => J₂
  let N : κ → (k : Fin 2) → Fin (J_two k) → ℕ
    | n, ⟨0, _⟩ => N₁ n
    | n, ⟨1, _⟩ => N₂ n
  let α : (k : Fin 2) → Fin (J_two k) → ℝ
    | ⟨0, _⟩ => α₁
    | ⟨1, _⟩ => α₂
  let z : (k : Fin 2) → Fin (J_two k) → EuclideanSpace ℝ (Fin q)
    | ⟨0, _⟩ => z₁
    | ⟨1, _⟩ => z₂
  let X_rec : ∀ n (k : Fin 2), Ω n → (Fin (J_two k) → EuclideanSpace ℝ (Fin p))
    | _, ⟨0, _⟩ => fun _ ↦ x₁
    | n, ⟨1, _⟩ => X₂ n
  let hAdh : (k : Fin 2) → Fin (J_two k) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)
    | ⟨0, _⟩ => hAdh₁
    | ⟨1, _⟩ => hAdh₂
  let xLim : (k : Fin 2) → Fin (J_two k) → EuclideanSpace ℝ (Fin p)
    | ⟨0, _⟩ => x₁
    | ⟨1, _⟩ => x₂
  let ε : ∀ n (k : Fin 2) (j : Fin (J_two k)), Fin (N n k j) → Ω n → ℝ
    | n, ⟨0, _⟩ => ε₁ n
    | n, ⟨1, _⟩ => ε₂ n
  let ν_center : (k : Fin 2) → Fin (J_two k) → Measure ℝ
    | ⟨0, _⟩ => ν₁
    | ⟨1, _⟩ => ν₂
  let Y : ∀ n (k : Fin 2) (j : Fin (J_two k)), Fin (N n k j) → Ω n → ℝ
    | n, ⟨0, _⟩ => Y₁ n
    | n, ⟨1, _⟩ => Y₂ n
  let instProb : ∀ k j, IsProbabilityMeasure (ν_center k j)
    | ⟨0, _⟩ => ‹_›
    | ⟨1, _⟩ => ‹_›
  have htot' : Tendsto (fun n ↦ (totalSampleSize J_two (N n) : ℝ)) l atTop := by
    have hEq : (fun n ↦ (totalSampleSize J_two (N n) : ℝ)) =
        (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) := by
      ext n
      simp only [totalSampleSize_def, totalSampleSize2_def, Fin.sum_univ_two]
      rfl
    rwa [hEq]
  let hX_meas' : ∀ n (k : Fin 2), Measurable (X_rec n k)
    | _, ⟨0, _⟩ => measurable_const
    | n, ⟨1, _⟩ => hX₂_meas n
  let hCI' : ∀ n (k : Fin 2), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J_two k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J_two (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              ε n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J_two k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω)
        inferInstance)
      (hX_meas' n k).comap_le (P n)
    | n, ⟨0, isLt⟩ => by
      have hPrefixConst :
          (fun ω (m : Fin (⟨0, isLt⟩ : Fin 2)) ↦
            ((fun j ↦ hAdh (finCastPred ⟨0, isLt⟩ m) j (X_rec n (finCastPred ⟨0, isLt⟩ m) ω j)),
              fun r : (Σ j : Fin (J_two (finCastPred ⟨0, isLt⟩ m)),
                  Fin (N n (finCastPred ⟨0, isLt⟩ m) j)) ↦
                ε n (finCastPred ⟨0, isLt⟩ m) r.fst r.snd ω)) =
          fun _ (m : Fin (⟨0, isLt⟩ : Fin 2)) ↦ Fin.elim0 m :=
        funext fun _ ↦ funext fun m ↦ Fin.elim0 m
      have hFBot :
          MeasurableSpace.comap
            (fun ω (m : Fin (⟨0, isLt⟩ : Fin 2)) ↦
              ((fun j ↦ hAdh (finCastPred ⟨0, isLt⟩ m) j (X_rec n (finCastPred ⟨0, isLt⟩ m) ω j)),
                fun r : (Σ j : Fin (J_two (finCastPred ⟨0, isLt⟩ m)),
                    Fin (N n (finCastPred ⟨0, isLt⟩ m) j)) ↦
                  ε n (finCastPred ⟨0, isLt⟩ m) r.fst r.snd ω))
            inferInstance = ⊥ := by
        rw [hPrefixConst]
        exact @MeasurableSpace.comap_const _ _ inferInstance
          (fun m : Fin (⟨0, isLt⟩ : Fin 2) ↦ Fin.elim0 m)
      rw [hFBot]
      refine TauCeti.Probability.condIndep_of_indicator_condExp_eq bot_le
        (measurable_const (a := x₁)).comap_le
        (measurable_pi_iff.mpr
          fun (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ hε₁_meas n r.1 r.2).comap_le
        fun H _ ↦ by rw [bot_sup_eq]
    | n, ⟨1, isLt⟩ => by
      have hComapEq :
          MeasurableSpace.comap
            (fun ω (m : Fin (⟨1, isLt⟩ : Fin 2)) ↦
              ((fun j ↦ hAdh (finCastPred ⟨1, isLt⟩ m) j (X_rec n (finCastPred ⟨1, isLt⟩ m) ω j)),
                fun r : (Σ j : Fin (J_two (finCastPred ⟨1, isLt⟩ m)),
                    Fin (N n (finCastPred ⟨1, isLt⟩ m) j)) ↦
                  ε n (finCastPred ⟨1, isLt⟩ m) r.fst r.snd ω))
            inferInstance =
          MeasurableSpace.comap
            (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
              fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.fst r.snd ω))
            inferInstance := by
        let T : Fin (⟨1, isLt⟩ : Fin 2) → Type _ := fun m ↦
          (Fin (J_two (finCastPred ⟨1, isLt⟩ m)) → EuclideanSpace ℝ (Fin p)) ×
          ((Σ j : Fin (J_two (finCastPred ⟨1, isLt⟩ m)),
            Fin (N n (finCastPred ⟨1, isLt⟩ m) j)) → ℝ)
        let T₀ : Type _ :=
          (Fin J₁ → EuclideanSpace ℝ (Fin p)) ×
          ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)
        let φ : T₀ → ∀ m : Fin (⟨1, isLt⟩ : Fin 2), T m := fun p m ↦ match m with
          | ⟨0, _⟩ => p
          | ⟨k + 1, hk⟩ => False.elim (Nat.not_lt_zero k (Nat.succ_lt_succ_iff.mp hk))
        let ψ : (∀ m : Fin (⟨1, isLt⟩ : Fin 2), T m) → T₀ := fun q ↦ q 0
        have hφ : Measurable φ := by
          refine measurable_pi_iff.mpr fun m ↦ ?_
          rcases m with ⟨_ | k, hk⟩
          · exact measurable_id
          · exact False.elim (Nat.not_lt_zero k (Nat.succ_lt_succ_iff.mp hk))
        have hψ : Measurable ψ := measurable_pi_apply 0
        have hComp1 :
            (fun ω (m : Fin (⟨1, isLt⟩ : Fin 2)) ↦
              ((fun j ↦ hAdh (finCastPred ⟨1, isLt⟩ m) j (X_rec n (finCastPred ⟨1, isLt⟩ m) ω j)),
                fun r : (Σ j : Fin (J_two (finCastPred ⟨1, isLt⟩ m)),
                    Fin (N n (finCastPred ⟨1, isLt⟩ m) j)) ↦
                  ε n (finCastPred ⟨1, isLt⟩ m) r.fst r.snd ω)) =
            φ ∘ (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
              fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.fst r.snd ω)) := by
          ext ω m
          · rcases m with ⟨_ | k, hk⟩
            · rfl
            · exact False.elim (Nat.not_lt_zero k (Nat.succ_lt_succ_iff.mp hk))
          · rcases m with ⟨_ | k, hk⟩
            · rfl
            · exact False.elim (Nat.not_lt_zero k (Nat.succ_lt_succ_iff.mp hk))
        have hComp2 :
            (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
              fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.fst r.snd ω)) =
            ψ ∘ (fun ω (m : Fin (⟨1, isLt⟩ : Fin 2)) ↦
              ((fun j ↦ hAdh (finCastPred ⟨1, isLt⟩ m) j (X_rec n (finCastPred ⟨1, isLt⟩ m) ω j)),
                fun r : (Σ j : Fin (J_two (finCastPred ⟨1, isLt⟩ m)),
                    Fin (N n (finCastPred ⟨1, isLt⟩ m) j)) ↦
                  ε n (finCastPred ⟨1, isLt⟩ m) r.fst r.snd ω)) := rfl
        refine le_antisymm ?_ ?_
        · rw [hComp1, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hφ.comap_le
        · rw [hComp2, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hψ.comap_le
      rw [hComapEq]
      exact hCI n
  let hCondLaw' : ∀ n (k : Fin 2)
      (s : Set ((Σ j : Fin (J_two k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J_two k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J_two k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J_two k), Fin (N n k j)) ↦
            ν_center k r.1)).real s
    | n, ⟨0, isLt⟩ => by
      intro s hs
      have hBot :
          (inferInstance : MeasurableSpace (Fin (J_two ⟨0, isLt⟩) → EuclideanSpace ℝ (Fin p))).comap
            (fun _ : Ω n ↦ x₁) = ⊥ :=
        @MeasurableSpace.comap_const _ _ inferInstance x₁
      change (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J_two ⟨0, isLt⟩), Fin (N n ⟨0, isLt⟩ j)) ↦
            ε n ⟨0, isLt⟩ r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J_two ⟨0, isLt⟩) → EuclideanSpace ℝ (Fin p))).comap
            (fun _ : Ω n ↦ x₁)] =ᵐ[P n]
        fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J_two ⟨0, isLt⟩), Fin (N n ⟨0, isLt⟩ j)) ↦
          ν_center ⟨0, isLt⟩ r.1)).real s
      rw [hBot, condExp_bot (s.indicator (fun _ ↦ (1 : ℝ)) ∘
        fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω)]
      refine Filter.EventuallyEq.of_eq ?_
      ext ω
      have hInd : s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω' (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω') =
          ((fun ω' (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω') ⁻¹' s).indicator
            (fun _ ↦ (1 : ℝ)) := by
        ext ω'; rfl
      change ∫ ω', (s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω'' (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω'')) ω' ∂(P n) =
        (Measure.pi (fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s
      rw [hInd, integral_indicator ((measurable_pi_iff.mpr
        fun (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ hε₁_meas n r.1 r.2) hs),
        setIntegral_const, smul_eq_mul, mul_one]
      exact hCondLaw₁ n s hs
    | n, ⟨1, _⟩ => hCondLaw₂ n
  have hMain := tendsto_measureReal_sSup_lagoEstEq_ge (K := 2) (J := J_two) hh hB βStar
    N htot' α
    (fun k j ↦ by
      fin_cases k
      · exact hα₁ j
      · exact hα₂ j)
    (fun k j ↦ by
      fin_cases k
      · have hEq : (fun n ↦ (N n 0 j : ℝ) / (totalSampleSize J_two (N n) : ℝ)) =
            (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) := by
          ext n
          simp only [totalSampleSize_def, totalSampleSize2_def, Fin.sum_univ_two]
          rfl
        rw [hEq]
        exact hRatio₁ j
      · have hEq : (fun n ↦ (N n 1 j : ℝ) / (totalSampleSize J_two (N n) : ℝ)) =
            (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) := by
          ext n
          simp only [totalSampleSize_def, totalSampleSize2_def, Fin.sum_univ_two]
          rfl
        rw [hEq]
        exact hRatio₂ j)
    z X_rec hX_meas' hAdh
    (fun k j ↦ by
      fin_cases k
      · exact hhAdh₁_cont j
      · exact hhAdh₂_cont j)
    xLim
    (fun k j δ hδ ↦ by
      fin_cases k
      · simp [X_rec, xLim, hδ.not_ge, tendsto_const_nhds]
      · exact hX₂_conv j δ hδ)
    ε
    (fun n k j i ↦ by
      fin_cases k
      · exact hε₁_meas n j i
      · exact hε₂_meas n j i)
    ν_center
    (fun k j ↦ by
      fin_cases k
      · exact hν₁_mean j
      · exact hν₂_mean j)
    (fun n k j i ω ↦ by
      fin_cases k
      · exact hε₁_bdd n j i ω
      · exact hε₂_bdd n j i ω)
    hCI' hCondLaw' Y
    (fun n k ↦ by
      fin_cases k
      · exact hY₁_eq n
      · exact hY₂_eq n)
  intro δ hδ
  refine (hMain δ hδ).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  refine iff_of_eq (congrArg (fun x ↦ δ ≤ x) (congrArg sSup (congrArg (· '' Set.univ) ?_)))
  ext ⟨β, _⟩
  dsimp only
  have hEst : lagoEstEq h J_two (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
      (fun k j i ↦ Y n k j i ω) β =
      lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) β := by
    simp only [lagoEstEq_def, lagoEstEq2_def, Fin.sum_univ_two, totalSampleSize_def,
      totalSampleSize2_def]
    rfl
  have hLim : lagoLimitEq h J_two α (fun k j ↦ hAdh k j (xLim k j)) z βStar β =
      lagoLimitEq2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar β := by
    simp only [lagoLimitEq_def, lagoLimitEq2_def, Fin.sum_univ_two]
    rfl
  rw [hEst, hLim]

end UniformEstimatingEquations

/-! ### 3. Compact Z-Estimator Consistency and Plug-In Optimal Intervention Consistency -/

section ParameterAndOptimizerConsistency

/-- **Compact Z-estimator consistency** (van der Vaart, Theorem 5.9 on compact parameter spaces):
if `u : E → F` is continuous on a compact set `B`, `βStar` is the unique zero of `u` on `B`,
`sup_{β ∈ B} ‖U n ω β - u β‖ →_P 0`, and `βHat n ω ∈ B` is an approximate root satisfying
`‖U n ω (βHat n ω)‖ →_P 0` (in particular, `U n ω (βHat n ω) = 0`), then `βHat n →_P βStar`. -/
theorem tendsto_measureReal_dist_ge_of_tendsto_sSup_zero
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {B : Set E} (hB : IsCompact B) (βStar : E)
    (u : E → F) (hu : ContinuousOn u B)
    (hu_uniq : ∀ β ∈ B, β ≠ βStar → u β ≠ 0)
    (U : ∀ n, Ω n → E → F) (hU_cont : ∀ n ω, ContinuousOn (U n ω) B)
    (βHat : ∀ n, Ω n → E) (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hUnif : ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦ ‖U n ω β.1 - u β.1‖) '' Set.univ)}) l (𝓝 0))
    (hZero : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ‖U n ω (βHat n ω)‖}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ dist (βHat n ω) βStar}) l (𝓝 0) := by
  intro ε hε
  let Kε : Set E := {β ∈ B | ε ≤ dist β βStar}
  have hKε_compact : IsCompact Kε :=
    hB.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  rcases Kε.eq_empty_or_nonempty with hKε_empty | hKε_ne
  · have hEmpty : ∀ n, {ω : Ω n | ε ≤ dist (βHat n ω) βStar} = ∅ := fun n ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hle
      have hmem : βHat n ω ∈ Kε := ⟨hβHat_mem n ω, hle⟩
      rw [hKε_empty] at hmem
      exact hmem
    simp_rw [hEmpty, measureReal_empty]
    exact tendsto_const_nhds
  · obtain ⟨βmin, hβmin_mem, hβmin_min⟩ :=
      hKε_compact.exists_isMinOn hKε_ne (hu.norm.mono fun _ h ↦ h.1)
    have hβmin_ne : βmin ≠ βStar := fun heq ↦ by
      have hle : ε ≤ dist βmin βStar := hβmin_mem.2
      rw [heq, dist_self] at hle
      exact not_le_of_gt hε hle
    let η : ℝ := ‖u βmin‖
    have hη_pos : 0 < η := norm_pos_iff.mpr (hu_uniq βmin hβmin_mem.1 hβmin_ne)
    have hη_le : ∀ β ∈ Kε, η ≤ ‖u β‖ := fun β hβ ↦ hβmin_min hβ
    have hSub : ∀ n, {ω : Ω n | ε ≤ dist (βHat n ω) βStar} ⊆
        {ω : Ω n | η / 2 ≤ sSup ((fun β : B ↦ ‖U n ω β.1 - u β.1‖) '' Set.univ)} ∪
        {ω : Ω n | η / 2 ≤ ‖U n ω (βHat n ω)‖} := by
      intro n ω hω
      have hK_mem : βHat n ω ∈ Kε := ⟨hβHat_mem n ω, hω⟩
      have hNormGe : η ≤ ‖u (βHat n ω)‖ := hη_le (βHat n ω) hK_mem
      have hTri :
          ‖u (βHat n ω)‖ ≤ ‖U n ω (βHat n ω) - u (βHat n ω)‖ + ‖U n ω (βHat n ω)‖ := by
        calc ‖u (βHat n ω)‖
            = ‖-(U n ω (βHat n ω) - u (βHat n ω)) + U n ω (βHat n ω)‖ := by
              congr 1; abel
          _ ≤ ‖-(U n ω (βHat n ω) - u (βHat n ω))‖ + ‖U n ω (βHat n ω)‖ := norm_add_le _ _
          _ = ‖U n ω (βHat n ω) - u (βHat n ω)‖ + ‖U n ω (βHat n ω)‖ := by rw [norm_neg]
      have hBdd : BddAbove ((fun β : B ↦ ‖U n ω β.1 - u β.1‖) '' Set.univ) := by
        have hCompB : IsCompact (Set.univ : Set B) := isCompact_iff_isCompact_univ.mp hB
        have hContSub : Continuous (fun β : B ↦ ‖U n ω β.1 - u β.1‖) :=
          continuousOn_iff_continuous_domRestrict.mp ((hU_cont n ω).sub hu).norm
        exact hCompB.bddAbove_image hContSub.continuousOn
      have hLeSup : ‖U n ω (βHat n ω) - u (βHat n ω)‖ ≤
          sSup ((fun β : B ↦ ‖U n ω β.1 - u β.1‖) '' Set.univ) :=
        le_csSup hBdd ⟨⟨βHat n ω, hβHat_mem n ω⟩, Set.mem_univ _, rfl⟩
      by_cases h1 : η / 2 ≤ ‖U n ω (βHat n ω)‖
      · exact Or.inr h1
      · refine Or.inl ?_
        have h2 : η / 2 ≤ ‖U n ω (βHat n ω) - u (βHat n ω)‖ := by linarith
        exact h2.trans hLeSup
    have hLim : Tendsto (fun n ↦
        (P n).real {ω | η / 2 ≤ sSup ((fun β : B ↦ ‖U n ω β.1 - u β.1‖) '' Set.univ)} +
        (P n).real {ω | η / 2 ≤ ‖U n ω (βHat n ω)‖}) l (𝓝 0) := by
      simpa using (hUnif (η / 2) (half_pos hη_pos)).add (hZero (η / 2) (half_pos hη_pos))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    exact (measureReal_mono (hSub n) (measure_ne_top (P n) _)).trans
      (measureReal_union_le _ _)

private theorem continuousOn_lagoEstEq {K p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (J : Fin K → ℕ) (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (B : Set (EuclideanSpace ℝ (ParamIdx p q))) :
    ContinuousOn (lagoEstEq h J n_jk a z Y) B := by
  refine Continuous.continuousOn ?_
  change Continuous (fun β : EuclideanSpace ℝ (ParamIdx p q) ↦
    ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
      ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
        glmObsScore h (a k j) (z k j) (Y k j i) β)
  exact Continuous.const_smul (M := ℝ)
    (α := EuclideanSpace ℝ (ParamIdx p q)) (β := EuclideanSpace ℝ (ParamIdx p q))
    (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_finsetSum Finset.univ fun i _ ↦ by
          have hη : Continuous (fun β : EuclideanSpace ℝ (ParamIdx p q) ↦
              ⟪designVec (a k j) (z k j), β⟫_ℝ) :=
            continuous_const.inner continuous_id
          have h1 : Continuous (fun β : EuclideanSpace ℝ (ParamIdx p q) ↦
              Y k j i - glmMean h (a k j) (z k j) β) :=
            continuous_const.sub (hh.continuous.comp hη)
          have h2 : Continuous (fun β : EuclideanSpace ℝ (ParamIdx p q) ↦
              glmScoreFactor h (a k j) (z k j) β) :=
            (hh.continuous_deriv_one.comp hη).smul continuous_const
          exact h1.smul h2) _

/-- GLM specialization of `condIndep_errors_of_condIndep_outcomes`: under the $K$-stage GLM
outcome equation `Y = glmMean + ε`, conditional independence of `(A_{<k}, Y_{<k})` and `(A_k, Y_k)`
given `X_rec k` (Assumption `\ref{k>3_main_assum_1_1}`) implies conditional independence of
`(A_{<k}, ε_{<k})` and `ε_k` given `X_rec k`. -/
theorem condIndep_glm_errors_of_outcomes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {K p q : ℕ} {J : Fin K → ℕ}
    {h : ℝ → ℝ} (hh : Continuous h)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N : (k : Fin K) → Fin (J k) → ℕ)
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ k : Fin K, Ω → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ k, Measurable (X_rec k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (ε Y : ∀ (k : Fin K) (j : Fin (J k)), Fin (N k j) → Ω → ℝ)
    (hε_meas : ∀ k j i, Measurable (ε k j i))
    (hY_eq : ∀ k j i ω,
      Y k j i ω = glmMean h (hAdh k j (X_rec k ω j)) (z k j) βStar + ε k j i ω)
    (k : Fin K)
    (hCI_Y : CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N (finCastPred k m) j)) ↦
              Y (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦
          ((fun j ↦ hAdh k j (X_rec k ω j)),
            fun r : (Σ j : Fin (J k), Fin (N k j)) ↦ Y k r.1 r.2 ω))
        inferInstance)
      (hX_meas k).comap_le P) :
    CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N (finCastPred k m) j)) ↦
              ε (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J k), Fin (N k j)) ↦ ε k r.1 r.2 ω)
        inferInstance)
      (hX_meas k).comap_le P :=
  condIndep_errors_of_condIndep_outcomes
    (α := fun m ↦ Fin (J m) → EuclideanSpace ℝ (Fin p))
    (δ := fun m ↦ Fin (J m) → EuclideanSpace ℝ (Fin p))
    (ι := fun m ↦ Σ j : Fin (J m), Fin (N m j))
    X_rec hX_meas
    (fun m x j ↦ hAdh m j (x j))
    (fun m ↦ measurable_pi_iff.mpr fun j ↦
      (hhAdh_cont m j).measurable.comp (measurable_pi_apply j))
    (fun m a r ↦ glmMean h (a r.1) (z m r.1) βStar)
    (fun m ↦ measurable_pi_iff.mpr fun r ↦
      (continuous_glmMean_left hh (z m r.1) βStar).measurable.comp (measurable_pi_apply r.1))
    (fun m ω r ↦ ε m r.1 r.2 ω) (fun m ω r ↦ Y m r.1 r.2 ω)
    (fun m ↦ measurable_pi_iff.mpr fun r ↦ hε_meas m r.1 r.2)
    (fun m ω r ↦ hY_eq m r.1 r.2 ω) k hCI_Y

/-- Two-stage GLM specialization of `condIndep_errors2_of_condIndep_outcomes2`: under the two-stage
GLM outcome equations, conditional independence of `(a₁, Y₁)` and `(A₂, Y₂)` given `X₂`
(Assumption `\ref{main_assum_1}`) implies conditional independence of `(a₁, ε₁)` and `ε₂` given
`X₂`. -/
theorem condIndep_glm_errors2_of_outcomes2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {p q J₁ J₂ : ℕ}
    {h : ℝ → ℝ} (hh : Continuous h)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : Fin J₁ → ℕ) (N₂ : Fin J₂ → ℕ)
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : Ω → (Fin J₂ → EuclideanSpace ℝ (Fin p))) (hX₂_meas : Measurable X₂)
    (hAdh : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (ε₁ Y₁ : ∀ j : Fin J₁, Fin (N₁ j) → Ω → ℝ)
    (ε₂ Y₂ : ∀ j : Fin J₂, Fin (N₂ j) → Ω → ℝ)
    (hε₁_meas : ∀ j i, Measurable (ε₁ j i)) (hε₂_meas : ∀ j i, Measurable (ε₂ j i))
    (hY₁_eq : ∀ j i ω, Y₁ j i ω = glmMean h (hAdh j (x₁ j)) (z₁ j) βStar + ε₁ j i ω)
    (hY₂_eq : ∀ j i ω, Y₂ j i ω = glmMean h (hAdh₂ j (X₂ ω j)) (z₂ j) βStar + ε₂ j i ω)
    (hCI_Y : CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap X₂)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ j)) ↦ Y₁ r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ ω j)),
          fun r : (Σ j : Fin J₂, Fin (N₂ j)) ↦ Y₂ r.1 r.2 ω))
        inferInstance)
      hX₂_meas.comap_le P) :
    CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap X₂)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ j)) ↦ ε₁ r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin J₂, Fin (N₂ j)) ↦ ε₂ r.1 r.2 ω)
        inferInstance)
      hX₂_meas.comap_le P :=
  condIndep_errors2_of_condIndep_outcomes2
    (α₂ := Fin J₂ → EuclideanSpace ℝ (Fin p))
    (δ₁ := Fin J₁ → EuclideanSpace ℝ (Fin p))
    (δ₂ := Fin J₂ → EuclideanSpace ℝ (Fin p))
    (ι₁ := Σ j : Fin J₁, Fin (N₁ j))
    (ι₂ := Σ j : Fin J₂, Fin (N₂ j))
    X₂ hX₂_meas (fun j ↦ hAdh j (x₁ j))
    (fun x j ↦ hAdh₂ j (x j))
    (measurable_pi_iff.mpr fun j ↦ (hhAdh₂_cont j).measurable.comp (measurable_pi_apply j))
    (fun r ↦ glmMean h (hAdh r.1 (x₁ r.1)) (z₁ r.1) βStar)
    (fun a r ↦ glmMean h (a r.1) (z₂ r.1) βStar)
    (measurable_pi_iff.mpr fun r ↦
      (continuous_glmMean_left hh (z₂ r.1) βStar).measurable.comp (measurable_pi_apply r.1))
    (fun ω r ↦ ε₁ r.1 r.2 ω) (fun ω r ↦ ε₂ r.1 r.2 ω)
    (measurable_pi_iff.mpr fun r ↦ hε₁_meas r.1 r.2)
    (measurable_pi_iff.mpr fun r ↦ hε₂_meas r.1 r.2)
    (fun ω r ↦ Y₁ r.1 r.2 ω) (fun ω r ↦ Y₂ r.1 r.2 ω)
    (fun ω r ↦ hY₁_eq r.1 r.2 ω) (fun ω r ↦ hY₂_eq r.1 r.2 ω) hCI_Y

/-- **$K$-stage LAGO general Z-estimator consistency**: if `βHat n ω ∈ B` solves
`U_K^{(g)}(βHat n ω) = 0` and `βStar` is the unique zero of `u_K^{(g)}` on the compact
parameter set `B`, then `βHat n →_P βStar` under verbatim outcome-level conditional independence
(Assumption `\ref{k>3_main_assum_1_1}`). -/
theorem lago_consistency_general_multi
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N : κ → (k : Fin K) → Fin (J k) → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) l atTop)
    (α : (k : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j)
    (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ))
      l (𝓝 (α k j)))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hX_conv : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0))
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hY_eq : ∀ n k j i ω,
      Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              Y n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦
          ((fun j ↦ hAdh k j (X_rec n k ω j)),
            fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k r.1 r.2 ω))
        inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K)
      (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s)
    (hUniq : ∀ β ∈ B, β ≠ βStar →
      lagoLimitEq h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar β ≠ 0)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω,
      lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
        (fun k j i ↦ Y n k j i ω) (βHat n ω) = 0) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0) := by
  have hCI_err : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              ε n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω)
        inferInstance)
      (hX_meas n k).comap_le (P n) :=
    fun n k ↦ condIndep_glm_errors_of_outcomes hh.continuous βStar (N n) z (X_rec n)
      (hX_meas n) hAdh hhAdh_cont (ε n) (Y n) (hε_meas n) (hY_eq n) k (hCI n k)
  refine tendsto_measureReal_dist_ge_of_tendsto_sSup_zero hB βStar
    (lagoLimitEq h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar)
    (continuous_lagoLimitEq hh J α (fun k j ↦ hAdh k j (xLim k j)) z βStar).continuousOn
    hUniq
    (fun n ω β ↦ lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
      (fun k j i ↦ Y n k j i ω) β)
    (fun n ω ↦ continuousOn_lagoEstEq hh J (N n) _ z _ B)
    βHat hβHat_mem
    (tendsto_measureReal_sSup_lagoEstEq_ge hh hB βStar N htot α hα_pos hRatio z
      X_rec hX_meas hAdh hhAdh_cont xLim hX_conv ε hε_meas ν_center hν_mean hε_bdd
      hCI_err hCondLaw Y hY_eq)
    (fun δ hδ ↦ by
      have hEmpty : ∀ n, {ω : Ω n | δ ≤
          ‖lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
            (fun k j i ↦ Y n k j i ω) (βHat n ω)‖} = ∅ := fun n ↦ by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hβHat_root n ω, norm_zero]
        exact hδ
      simp_rw [hEmpty, measureReal_empty]
      exact tendsto_const_nhds)

/-- **$K$-stage LAGO consistency under full-rank design variation**
(Theorem `\ref{K>2 thm}` consistency part): when `h` is strictly increasing with `0 < deriv h t`
everywhere and the limiting design vectors `(1, aLim_{jk}^T, z_{jk}^T)^T` span `ℝ^{1+p+q}`,
`βStar` is automatically the unique global zero of `u_K^{(g)}`, yielding `βHat n →_P βStar`. -/
theorem lago_consistency_fullRank_multi
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_mono : StrictMono h) (hh_deriv : ∀ t : ℝ, 0 < deriv h t)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N : κ → (k : Fin K) → Fin (J k) → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) l atTop)
    (α : (k : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j)
    (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ))
      l (𝓝 (α k j)))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hX_conv : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0))
    (hspan : Submodule.span ℝ {designVec (hAdh k j (xLim k j)) (z k j) |
      (k : Fin K) (j : Fin (J k)) (_ : 0 < α k j)} = ⊤)
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hY_eq : ∀ n k j i ω,
      Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              Y n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦
          ((fun j ↦ hAdh k j (X_rec n k ω j)),
            fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k r.1 r.2 ω))
        inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K)
      (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω,
      lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
        (fun k j i ↦ Y n k j i ω) (βHat n ω) = 0) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0) := by
  refine lago_consistency_general_multi hh hB βStar N htot α hα_pos hRatio z
    X_rec hX_meas hAdh hhAdh_cont xLim hX_conv ε hε_meas ν_center hν_mean hε_bdd
    Y hY_eq hCI hCondLaw ?_ βHat hβHat_mem hβHat_root
  intro β _ hne hzero
  exact hne (unique_zero_lagoLimitEq_of_fullRank hh_mono hh_deriv
    (fun k j ↦ (hα_pos k j).le) hspan β hzero)

/-- **Two-stage LAGO consistency with general link function**
(Theorem `\ref{GLM_consistency_general}`): under Assumptions `\ref{glm_model_assumption}`--
`\ref{ind_error}` (with verbatim outcome-level Assumption `\ref{main_assum_1}`) and uniqueness of
`βStar` as a zero of `u^{(g)}` on the compact parameter space `B`, the GEE root `βHat n`
converges in probability to `βStar`. -/
theorem lago_consistency_general
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q J₁ J₂ : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : κ → Fin J₁ → ℕ) (N₂ : κ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) l atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → (Fin J₂ → EuclideanSpace ℝ (Fin p)))
    (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)}) l (𝓝 0))
    (ε₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (ε₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i))
    (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    {C_err : ℝ}
    (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω,
      Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n))
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ Y₁ n r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
          fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ Y₂ n r.1 r.2 ω))
        inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)),
      MeasurableSet s →
        (P n).real ((fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) =
          (Measure.pi (fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j : Fin J₂, Fin (N₂ n j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap
            (X₂ n)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ ν₂ r.1)).real s)
    (hUniq : ∀ β ∈ B, β ≠ βStar →
      lagoLimitEq2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar β ≠ 0)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω,
      lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
        (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) = 0) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0) := by
  have hCI_err : ∀ n, CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n))
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω)
        inferInstance)
      (hX₂_meas n).comap_le (P n) :=
    fun n ↦ condIndep_glm_errors2_of_outcomes2 hh.continuous βStar (N₁ n) (N₂ n) z₁ z₂ x₁
      (X₂ n) (hX₂_meas n) hAdh₁ hAdh₂ hhAdh₂_cont (ε₁ n) (Y₁ n) (ε₂ n) (Y₂ n)
      (hε₁_meas n) (hε₂_meas n) (hY₁_eq n) (hY₂_eq n) (hCI n)
  have hCont₂ : ∀ n ω, ContinuousOn
      (fun β ↦ lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
        (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) β) B := fun n ω ↦ by
    have hEq : (fun β ↦ lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
        (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) β) =
        lagoEstEq h ![J₁, J₂] (pairStageCenter (N₁ n) (N₂ n))
          (pairStageCenter (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (X₂ n ω j)))
          (pairStageCenter z₁ z₂)
          (pairStageObs (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)) :=
      funext fun β ↦ (lagoEstEq_two _ _ _ _ _ _ _ _ _ _ _ β).symm
    rw [hEq]
    exact continuousOn_lagoEstEq hh ![J₁, J₂] _ _ _ _ B
  refine tendsto_measureReal_dist_ge_of_tendsto_sSup_zero hB βStar
    (lagoLimitEq2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar)
    ?_ hUniq _ hCont₂ βHat hβHat_mem
    (tendsto_measureReal_sSup_lagoEstEq2_ge hh hB βStar N₁ N₂ htot α₁ α₂ hα₁ hα₂
      hRatio₁ hRatio₂ z₁ z₂ x₁ X₂ hX₂_meas hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv
      ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ hν₁_mean hν₂_mean hε₁_bdd hε₂_bdd
      hCI_err hCondLaw₁ hCondLaw₂ Y₁ Y₂ hY₁_eq hY₂_eq)
    (fun δ hδ ↦ by
      have hEmpty : ∀ n, {ω : Ω n | δ ≤
          ‖lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
            (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
            (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω)‖} = ∅ := fun n ↦ by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hβHat_root n ω, norm_zero]
        exact hδ
      simp_rw [hEmpty, measureReal_empty]
      exact tendsto_const_nhds)
  have hLimEq : lagoLimitEq2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar =
      lagoLimitEq h ![J₁, J₂] (pairStageCenter α₁ α₂)
        (pairStageCenter (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)))
        (pairStageCenter z₁ z₂) βStar :=
    funext fun β ↦ (lagoLimitEq_two _ _ _ _ _ _ _ _ _ _ β).symm
  rw [hLimEq]
  exact (continuous_lagoLimitEq hh ![J₁, J₂] _ _ _ βStar).continuousOn

/-- **Two-stage LAGO consistency under full-rank design variation**: specialization of
`lago_consistency_general` where global uniqueness of `βStar` as a zero of `u^{(g)}` is
discharged automatically from strict monotonicity of `h` (`0 < deriv h`) and full span of the
limiting design vectors. -/
theorem lago_consistency_fullRank2
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q J₁ J₂ : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_mono : StrictMono h) (hh_deriv : ∀ t : ℝ, 0 < deriv h t)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : κ → Fin J₁ → ℕ) (N₂ : κ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) l atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → (Fin J₂ → EuclideanSpace ℝ (Fin p)))
    (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)}) l (𝓝 0))
    (hspan : Submodule.span ℝ
      ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)} ∪
       {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    (ε₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (ε₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i))
    (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    {C_err : ℝ}
    (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω,
      Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n))
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ Y₁ n r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
          fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ Y₂ n r.1 r.2 ω))
        inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)),
      MeasurableSet s →
        (P n).real ((fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) =
          (Measure.pi (fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j : Fin J₂, Fin (N₂ n j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap
            (X₂ n)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ ν₂ r.1)).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω,
      lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
        (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) = 0) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0) := by
  refine lago_consistency_general hh hB βStar N₁ N₂ htot α₁ α₂ hα₁ hα₂
    hRatio₁ hRatio₂ z₁ z₂ x₁ X₂ hX₂_meas hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv
    ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ hν₁_mean hν₂_mean hε₁_bdd hε₂_bdd
    Y₁ Y₂ hY₁_eq hY₂_eq hCI hCondLaw₁ hCondLaw₂ ?_ βHat hβHat_mem hβHat_root
  intro β _ hne hzero
  exact hne (unique_zero_lagoLimitEq2_of_fullRank hh_mono hh_deriv
    (fun j ↦ (hα₁ j).le) (fun j ↦ (hα₂ j).le) hspan β hzero)

/-- **Two-stage LAGO consistency for the log link function**
(Appendix `\ref{consistency_appendix_loglink}`, Theorem 1 for $g = \log$, $h = \exp$):
under full-rank design variation, the log-link GEE estimator converges in probability to `βStar`. -/
theorem lago_consistency_logLink
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q J₁ J₂ : ℕ}
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : κ → Fin J₁ → ℕ) (N₂ : κ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) l atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → (Fin J₂ → EuclideanSpace ℝ (Fin p)))
    (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)}) l (𝓝 0))
    (hspan : Submodule.span ℝ
      ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)} ∪
       {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    (ε₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (ε₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i))
    (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    {C_err : ℝ}
    (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ)
    (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω,
      Y₁ n j i ω = glmMean Real.exp (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω,
      Y₂ n j i ω = glmMean Real.exp (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n))
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ Y₁ n r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
          fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ Y₂ n r.1 r.2 ω))
        inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)),
      MeasurableSet s →
        (P n).real ((fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) =
          (Measure.pi (fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j : Fin J₂, Fin (N₂ n j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap
            (X₂ n)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ ν₂ r.1)).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω,
      lagoEstEq2 Real.exp J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
        (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
        (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) = 0) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0) :=
  lago_consistency_fullRank2 (Real.contDiff_exp (n := 1)) Real.exp_strictMono
    (fun t ↦ by rw [Real.deriv_exp]; exact Real.exp_pos t)
    hB βStar N₁ N₂ htot α₁ α₂ hα₁ hα₂ hRatio₁ hRatio₂ z₁ z₂ x₁ X₂ hX₂_meas
    hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv hspan
    ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ hν₁_mean hν₂_mean hε₁_bdd hε₂_bdd
    Y₁ Y₂ hY₁_eq hY₂_eq hCI hCondLaw₁ hCondLaw₂ βHat hβHat_mem hβHat_root

/-- **End-to-end consistency in probability of the closed-form two-component greedy optimal
intervention estimator**: when `βHat n →_P βStar` (as established by `lago_consistency_general`),
the plug-in recommended intervention `greedyLinearOpt2D h L U z (βHat n ω) θ` converges in
probability to `greedyLinearOpt2D h L U z βStar θ`. -/
theorem lago_optimalIntervention_consistency_greedy2D
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {q : ℕ} {h : ℝ → ℝ} {L U : Fin 2 → ℝ} (z : EuclideanSpace ℝ (Fin q))
    {βStar : EuclideanSpace ℝ (ParamIdx 2 q)} (θ : ℝ)
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hLU0 : L 0 ≤ U 0) (hLU1 : L 1 ≤ U 1)
    (hβ0 : 0 < treatmentCoeff βStar 0) (hβ1 : 0 < treatmentCoeff βStar 1)
    {βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx 2 q)}
    (hβHat : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ dist (greedyLinearOpt2D h L U z (βHat n ω) θ)
        (greedyLinearOpt2D h L U z βStar θ)}) l (𝓝 0) :=
  tendsto_measureReal_dist_ge_greedyLinearOpt2D z θ hh_cont hh_mono hLU0 hLU1 hβ0 hβ1 hβHat

/-- **End-to-end consistency in probability of general constrained optimal intervention
estimators** (including both linear and cubic cost functions): when `βHat n →_P βStar`, any
plug-in solution `xHat n ω` of the constrained optimization problem converges in probability to
the unique population optimizer `xOpt`. -/
theorem lago_optimalIntervention_consistency_general
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {p q : ℕ} {C : EuclideanSpace ℝ (Fin p) → ℝ} {h : ℝ → ℝ} {L U : Fin p → ℝ}
    (z : EuclideanSpace ℝ (Fin q)) {βStar : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ}
    {xOpt : EuclideanSpace ℝ (Fin p)}
    (hC : Continuous C) (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hxOpt_feas : xOpt ∈ feasibleSet h L U z βStar θ)
    (hxOpt_uniq : ∀ x ∈ feasibleSet h L U z βStar θ, x ≠ xOpt → C xOpt < C x)
    (hSlater : ∃ xStrict ∈ boxSet L U, θ < glmMean h xStrict z βStar)
    {βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)}
    (hβHat : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0))
    {xHat : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)}
    (hxHat : ∀ n ω, IsOptimalIntervention C h L U z (βHat n ω) θ (xHat n ω)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ dist (xHat n ω) xOpt}) l (𝓝 0) :=
  tendsto_measureReal_dist_ge_of_isOptimalIntervention
    z hC hh_cont hh_mono hxOpt_feas hxOpt_uniq hSlater hβHat hxHat

end ParameterAndOptimizerConsistency

end Papers.arxiv_2307_06552
