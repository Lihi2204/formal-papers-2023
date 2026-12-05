module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed S. Al-Abiad, Md. Zoheb Hassan, Md.
   Jahangir Hossain, "Decentralized Model Dissemination Empowered Federated Learning in mmWave
   Aerial-Terrestrial Integrated Networks", arXiv:2303.00032 (v1),
   https://arxiv.org/abs/2303.00032v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2303_00032.Consensus
public import Papers.arxiv_2303_00032.DisseminationProtocol
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Probability.Moments.SampleMean

/-!
# FedMoD Expected Descent Lemma, Algorithm 2 Coupling, and Ergodic Convergence

Formalization of Lemma 1 (expected one-step descent, Appendix A), Theorem 1 (repaired Cesàro /
ergodic convergence bound), and the end-to-end coupling with Algorithm 2 via
two-tier hierarchical cluster aggregation and full inter-UAV dissemination from `arXiv:2303.00032v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_00032.integrable_comp_of_hasLipschitzGrad`,
  `Papers.arxiv_2303_00032.expectedGradNormSq`,
  `Papers.arxiv_2303_00032.expected_descent_tight`,
  `Papers.arxiv_2303_00032.expected_descent_lemma`: integrability of `L`-smooth objectives on
  `L^2` iterates, expected squared norm of the weighted local gradient, and tight
  (`m_u ^ 2 * σ ^ 2`) and stated (`m_u * σ ^ 2`) one-step expected descent bounds.
* `Papers.arxiv_2303_00032.single_step_grad_sq_bound`,
  `Papers.arxiv_2303_00032.ergodic_convergence_bound`,
  `Papers.arxiv_2303_00032.exists_min_iterate_grad_sq_bound`: full-dissemination single-step
  gradient bound and repaired `T`-step Cesàro/ergodic convergence rate.
* `Papers.arxiv_2303_00032.fedMoD_alg1_ergodic_convergence`,
  `Papers.arxiv_2303_00032.fedMoD_alg1_complete_graph_convergence`,
  `Papers.arxiv_2303_00032.fedMoD_alg1_fig3_convergence`: end-to-end Algorithm 2 convergence
  theorems connecting local SGD updates, hierarchical cluster aggregation, and full inter-UAV
  dissemination consensus (abstract, complete-graph, and five-UAV Figure 3 trajectories).

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):

* Section III-C (Figure 3 , lines 450–484, and Algorithm 2 , lines
  496–523): `fedMoD_alg1_ergodic_convergence`, `fedMoD_alg1_complete_graph_convergence`,
  `fedMoD_alg1_fig3_convergence`.
* Section III-D, Lemma 1 (, , lines 543–557) and Appendix A
  (, lines 1131–1168): `integrable_comp_of_hasLipschitzGrad`, `expectedGradNormSq`,
  `expected_descent_tight`, `expected_descent_lemma`.
* Section III-D, Theorem 1 (, , , lines 567–586):
  `single_step_grad_sq_bound`, `ergodic_convergence_bound`, `exists_min_iterate_grad_sq_bound`.

## Formalization notes

* Section III-D, Theorem 1 (, Equation (14), line 571, and ,
  Equation (17), line 584) writes $\delta$ for $\lambda$ in Equation (14) and drops the
  $\frac{1}{T}$ telescoping factor when replacing
  $F(\tilde{u}(t)) - F(\tilde{u}(t+1))$ by $F(\tilde{u}(0)) - F(\tilde{u}(T))$; the repaired
  ergodic bound is proved under positive stepsize `0 < lr` and `0 < T` in
  `ergodic_convergence_bound`, and a multi-user counterexample is provided in
  `ConvergenceWitnesses.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00032

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Appendix A and Lemma 1: Expected One-Step Descent of the Global Loss -/

/-- Weighted Jensen inequality for squared norms on a normed space: when `0 ≤ m u` and
`∑ u ∈ Uinv, m u = 1`, `‖∑ u ∈ Uinv, m u • v u‖ ^ 2 ≤ ∑ u ∈ Uinv, m u * ‖v u‖ ^ 2`. -/
private lemma norm_weightedModelAvg_sq_le {U E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Uinv : Finset U} {m : U → ℝ} (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u)
    (hm_sum : ∑ u ∈ Uinv, m u = 1) (v : U → E) :
    ‖weightedModelAvg Uinv m v‖ ^ 2 ≤ ∑ u ∈ Uinv, m u * ‖v u‖ ^ 2 := by
  have hnorm : ‖weightedModelAvg Uinv m v‖ ≤ ∑ u ∈ Uinv, m u * ‖v u‖ := by
    rw [weightedModelAvg_def]
    refine (norm_sum_le Uinv _).trans_eq (Finset.sum_congr rfl fun u hu ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hm_nonneg u hu)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Uinv (fun u ↦ Real.sqrt (m u))
    (fun u ↦ Real.sqrt (m u) * ‖v u‖)
  have h1 : (∑ u ∈ Uinv, Real.sqrt (m u) * (Real.sqrt (m u) * ‖v u‖)) =
      ∑ u ∈ Uinv, m u * ‖v u‖ := Finset.sum_congr rfl fun u hu ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt (hm_nonneg u hu)]
  have h2 : (∑ u ∈ Uinv, Real.sqrt (m u) ^ 2) = 1 := by
    rw [← hm_sum]
    exact Finset.sum_congr rfl fun u hu ↦ Real.sq_sqrt (hm_nonneg u hu)
  have h3 : (∑ u ∈ Uinv, (Real.sqrt (m u) * ‖v u‖) ^ 2) = ∑ u ∈ Uinv, m u * ‖v u‖ ^ 2 :=
    Finset.sum_congr rfl fun u hu ↦ by rw [mul_pow, Real.sq_sqrt (hm_nonneg u hu)]
  rw [h1, h2, h3, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

private lemma memLp_finsetSum {U Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} {S : Finset U} {f : U → Ω → E} (hf : ∀ u ∈ S, MemLp (f u) 2 μ) :
    MemLp (fun ω ↦ ∑ u ∈ S, f u ω) 2 μ := by
  classical
  have hpi : MemLp (∑ u ∈ S, f u) 2 μ := by
    induction S using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))
  have hfun : (fun ω ↦ ∑ u ∈ S, f u ω) = ∑ u ∈ S, f u := by
    ext ω
    rw [Finset.sum_apply]
  rwa [hfun]

private lemma memLp_weightedModelAvg {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {Uinv : Finset U} {m : U → ℝ}
    {X : U → Ω → E} (hX : ∀ u ∈ Uinv, MemLp (X u) 2 μ) :
    MemLp (fun ω ↦ weightedModelAvg Uinv m (fun u ↦ X u ω)) 2 μ := by
  have hfun :
      (fun ω ↦ weightedModelAvg Uinv m (fun u ↦ X u ω)) =
        fun ω ↦ ∑ u ∈ Uinv, m u • X u ω := by
    ext ω
    exact weightedModelAvg_def Uinv m (fun u ↦ X u ω)
  rw [hfun]
  exact memLp_finsetSum fun u hu ↦ (hX u hu).const_smul (m u)

private lemma memLp_grad_of_hasLipschitzGrad {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {X : Ω → E} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ gradf (X ω)) 2 μ := by
  have hlip : LipschitzWith (Real.toNNReal L) (fun x ↦ gradf x - gradf 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right, Real.coe_toNNReal L hsmooth.nonneg] using
        hsmooth.lipschitz x y
  have hsub : MemLp (fun ω ↦ gradf (X ω) - gradf 0) 2 μ :=
    hlip.comp_memLp (sub_self (gradf 0)) hX
  have hconst : MemLp (fun _ : Ω ↦ gradf 0) 2 μ := memLp_const (gradf 0)
  have hadd : MemLp ((fun ω ↦ gradf (X ω) - gradf 0) + fun _ : Ω ↦ gradf 0) 2 μ :=
    hsub.add hconst
  have hfun :
      ((fun ω ↦ gradf (X ω) - gradf 0) + fun _ : Ω ↦ gradf 0) = fun ω ↦ gradf (X ω) := by
    ext ω
    exact sub_add_cancel (gradf (X ω)) (gradf 0)
  rwa [hfun] at hadd

/-- Every `L`-smooth function composed with an `L^2(μ; E)` random vector on a finite measure space
is `μ`-integrable, via the quadratic growth bound
`|f x| ≤ |f 0| + ‖gradf 0‖ * ‖x‖ + (L / 2) * ‖x‖ ^ 2`. -/
theorem integrable_comp_of_hasLipschitzGrad {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {X : Ω → E} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ f (X ω)) μ := by
  have hX1 : Integrable (fun ω ↦ ‖X ω‖) μ := (hX.integrable one_le_two).norm
  have hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX
  have hdom : Integrable (fun ω ↦ |f 0| + ‖gradf 0‖ * ‖X ω‖ + L / 2 * ‖X ω‖ ^ 2) μ :=
    ((integrable_const |f 0|).add (hX1.const_mul ‖gradf 0‖)).add (hX2.const_mul (L / 2))
  refine hdom.mono' (hsmooth.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hsmooth.abs_sub_sub_inner_le 0 (X ω)
  rw [sub_zero] at hsand
  have hcs : |⟪gradf 0, X ω⟫| ≤ ‖gradf 0‖ * ‖X ω‖ := abs_real_inner_le_norm (gradf 0) (X ω)
  have htri : |f (X ω)| ≤ |f 0| + |⟪gradf 0, X ω⟫| + |f (X ω) - f 0 - ⟪gradf 0, X ω⟫| := by
    have heq : f (X ω) = f 0 + ⟪gradf 0, X ω⟫ + (f (X ω) - f 0 - ⟪gradf 0, X ω⟫) := by ring
    calc
      |f (X ω)| = |(f 0 + ⟪gradf 0, X ω⟫) + (f (X ω) - f 0 - ⟪gradf 0, X ω⟫)| := by rw [← heq]
      _ ≤ |f 0 + ⟪gradf 0, X ω⟫| + |f (X ω) - f 0 - ⟪gradf 0, X ω⟫| := abs_add_le _ _
      _ ≤ |f 0| + |⟪gradf 0, X ω⟫| + |f (X ω) - f 0 - ⟪gradf 0, X ω⟫| :=
          add_le_add (abs_add_le _ _) le_rfl
  linarith

private lemma inner_bilin_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ :=
  memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hX hY)

/-- Expected squared norm `∫ ω, ‖weightedModelAvg Uinv m (fun u ↦ gradFu u (w u ω))‖ ^ 2 ∂μ`
of the `m`-weighted local gradients. -/
def expectedGradNormSq {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (Uinv : Finset U) (m : U → ℝ) (gradFu : U → E → E) (w : U → Ω → E) : ℝ :=
  ∫ ω, ‖weightedModelAvg Uinv m (fun u ↦ gradFu u (w u ω))‖ ^ 2 ∂μ

theorem expectedGradNormSq_def {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (Uinv : Finset U) (m : U → ℝ) (gradFu : U → E → E) (w : U → Ω → E) :
    expectedGradNormSq μ Uinv m gradFu w =
      ∫ ω, ‖weightedModelAvg Uinv m (fun u ↦ gradFu u (w u ω))‖ ^ 2 ∂μ := by
  rfl

/-- **Tight Expected One-Step Descent:** for `L`-smooth local losses, `HasClientNoiseAssumptions`,
and global-average evolution
`uBarNext ω = uBar ω - lr • weightedModelAvg Uinv m (fun u ↦ g t u ω)` with `0 ≤ lr`, the expected
global loss change is bounded with the tight client-noise variance sum
`∑ u ∈ Uinv, (m u) ^ 2 * σ ^ 2`. -/
theorem expected_descent_tight {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uinv : Finset U} {m : U → ℝ} (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u)
    (hm_sum : ∑ u ∈ Uinv, m u = 1)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 ≤ lr) (t : ℕ)
    {uBarNext : Ω → E}
    (hevol : ∀ ω, uBarNext ω =
      weightedModelAvg Uinv m (fun u ↦ w t u ω) -
        lr • weightedModelAvg Uinv m (fun u ↦ g t u ω)) :
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    let uBar := fun ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
    ∫ ω, F (uBarNext ω) ∂μ - ∫ ω, F (uBar ω) ∂μ ≤
      -(lr / 2) * ∫ ω, ‖gradF (uBar ω)‖ ^ 2 ∂μ +
        (lr ^ 2 * L / 2) * (∑ u ∈ Uinv, (m u) ^ 2 * σ ^ 2) -
        (lr / 2) * (1 - lr * L) * expectedGradNormSq μ Uinv m gradFu (w t) +
        (lr * L ^ 2 / 2) * ∫ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) ∂μ := by
  intro F gradF uBar
  rw [hasClientNoiseAssumptions_iff] at hnoise
  rcases hnoise with ⟨hw_meas, hw_L2, _, hg_L2, hmd, hvar, horth⟩
  have hFsmooth : TauCeti.HasLipschitzGrad L F gradF :=
    hasLipschitzGrad_weightedLoss hL hm_nonneg hm_sum hsmooth
  -- L^2 and measurability facts at step t
  have huBar_L2 : MemLp uBar 2 μ := memLp_weightedModelAvg fun u hu ↦ hw_L2 t u hu
  have hgBar_L2 : MemLp (fun ω ↦ weightedModelAvg Uinv m (fun u ↦ g t u ω)) 2 μ :=
    memLp_weightedModelAvg fun u hu ↦ hg_L2 t u hu
  have huBarNext_L2 : MemLp uBarNext 2 μ := by
    have hfun : uBarNext = fun ω ↦ uBar ω - lr • weightedModelAvg Uinv m (fun u ↦ g t u ω) :=
      funext hevol
    rw [hfun]
    exact huBar_L2.sub (hgBar_L2.const_smul lr)
  have hgradFu_L2 : ∀ u ∈ Uinv, MemLp (fun ω ↦ gradFu u (w t u ω)) 2 μ :=
    fun u hu ↦ memLp_grad_of_hasLipschitzGrad (hsmooth u hu) (hw_L2 t u hu)
  have hgradBar_L2 : MemLp (fun ω ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u (w t u ω))) 2 μ :=
    memLp_weightedModelAvg hgradFu_L2
  have hgradF_uBar_L2 : MemLp (fun ω ↦ gradF (uBar ω)) 2 μ :=
    memLp_grad_of_hasLipschitzGrad hFsmooth huBar_L2
  let ξ : U → Ω → E := fun u ω ↦ g t u ω - gradFu u (w t u ω)
  let ξBar : Ω → E := fun ω ↦ weightedModelAvg Uinv m (fun u ↦ ξ u ω)
  let GBar : Ω → E := fun ω ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u (w t u ω))
  have hξ_L2 : ∀ u ∈ Uinv, MemLp (ξ u) 2 μ := fun u hu ↦ (hg_L2 t u hu).sub (hgradFu_L2 u hu)
  have hξBar_L2 : MemLp ξBar 2 μ := memLp_weightedModelAvg hξ_L2
  have huBar_meas : StronglyMeasurable[ℱ t] uBar := by
    rw [show uBar = ∑ u ∈ Uinv, fun ω ↦ m u • w t u ω by
      ext ω; rw [Finset.sum_apply]; exact weightedModelAvg_def Uinv m _]
    exact Finset.stronglyMeasurable_sum Uinv fun u hu ↦ (hw_meas t u hu).const_smul (m u)
  have hgradF_meas : StronglyMeasurable[ℱ t] (fun ω ↦ gradF (uBar ω)) :=
    hFsmooth.continuous_grad.comp_stronglyMeasurable huBar_meas
  have hGBar_meas : StronglyMeasurable[ℱ t] GBar := by
    rw [show GBar = ∑ u ∈ Uinv, fun ω ↦ m u • gradFu u (w t u ω) by
      ext ω; rw [Finset.sum_apply]; exact weightedModelAvg_def Uinv m _]
    refine Finset.stronglyMeasurable_sum Uinv fun u hu ↦ ?_
    exact ((hsmooth u hu).continuous_grad.comp_stronglyMeasurable (hw_meas t u hu)).const_smul (m u)
  -- Step 1: Pointwise L-smoothness descent integrated over μ
  have hintF_next : Integrable (fun ω ↦ F (uBarNext ω)) μ :=
    integrable_comp_of_hasLipschitzGrad hFsmooth huBarNext_L2
  have hintF_curr : Integrable (fun ω ↦ F (uBar ω)) μ :=
    integrable_comp_of_hasLipschitzGrad hFsmooth huBar_L2
  have hg_decomp : ∀ ω, weightedModelAvg Uinv m (fun u ↦ g t u ω) = GBar ω + ξBar ω := fun ω ↦ by
    simp only [GBar, ξBar, ξ, weightedModelAvg_def, ← Finset.sum_add_distrib, ← smul_add,
      add_sub_cancel]
  have hpt : ∀ ω, F (uBarNext ω) - F (uBar ω) ≤
      -lr * ⟪gradF (uBar ω), GBar ω + ξBar ω⟫ + (lr ^ 2 * L / 2) * ‖GBar ω + ξBar ω‖ ^ 2 := by
    intro ω
    have hd := hFsmooth.apply_le_add_inner_add_div_norm_sq (uBar ω) (uBarNext ω)
    have hdiff : uBarNext ω - uBar ω = -(lr • (GBar ω + ξBar ω)) := by
      rw [hevol ω, hg_decomp ω, sub_sub_cancel_left]
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hlr] at hd
    linarith
  have hint_inner_sum : Integrable (fun ω ↦ ⟪gradF (uBar ω), GBar ω + ξBar ω⟫) μ :=
    inner_bilin_integrable hgradF_uBar_L2 (hgradBar_L2.add hξBar_L2)
  have hint_norm_sum : Integrable (fun ω ↦ ‖GBar ω + ξBar ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hgradBar_L2.add hξBar_L2).aestronglyMeasurable).1
      (hgradBar_L2.add hξBar_L2)
  have hstep1 :
      ∫ ω, F (uBarNext ω) ∂μ - ∫ ω, F (uBar ω) ∂μ ≤
        -lr * ∫ ω, ⟪gradF (uBar ω), GBar ω + ξBar ω⟫ ∂μ +
          (lr ^ 2 * L / 2) * ∫ ω, ‖GBar ω + ξBar ω‖ ^ 2 ∂μ := by
    rw [← integral_sub hintF_next hintF_curr]
    calc
      ∫ ω, (F (uBarNext ω) - F (uBar ω)) ∂μ
        ≤ ∫ ω, (-lr * ⟪gradF (uBar ω), GBar ω + ξBar ω⟫ +
            (lr ^ 2 * L / 2) * ‖GBar ω + ξBar ω‖ ^ 2) ∂μ :=
          integral_mono (hintF_next.sub hintF_curr)
            ((hint_inner_sum.const_mul (-lr)).add (hint_norm_sum.const_mul (lr ^ 2 * L / 2))) hpt
      _ = -lr * ∫ ω, ⟪gradF (uBar ω), GBar ω + ξBar ω⟫ ∂μ +
            (lr ^ 2 * L / 2) * ∫ ω, ‖GBar ω + ξBar ω‖ ^ 2 ∂μ := by
          rw [integral_add (hint_inner_sum.const_mul _) (hint_norm_sum.const_mul _),
            integral_const_mul, integral_const_mul]
  -- Step 2: Vanishing of martingale-difference cross terms against any ℱ_t-measurable L^2 vector
  have horth_ξBar : ∀ {X : Ω → E}, StronglyMeasurable[ℱ t] X → MemLp X 2 μ →
      ∫ ω, ⟪X ω, ξBar ω⟫ ∂μ = 0 := by
    intro X hX_m hX_L2
    have hexp : (fun ω ↦ ⟪X ω, ξBar ω⟫) =
        fun ω ↦ ∑ u ∈ Uinv, m u * ⟪X ω, ξ u ω⟫ := by
      ext ω
      simp only [ξBar, weightedModelAvg_def, inner_sum, real_inner_smul_right]
    rw [hexp, integral_finsetSum Uinv fun u hu ↦
      (inner_bilin_integrable hX_L2 (hξ_L2 u hu)).const_mul (m u)]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [integral_const_mul, (hmd u hu).integral_inner_left_eq_zero hX_m hX_L2 (hξ_L2 u hu),
      mul_zero]
  have hinner_split :
      ∫ ω, ⟪gradF (uBar ω), GBar ω + ξBar ω⟫ ∂μ = ∫ ω, ⟪gradF (uBar ω), GBar ω⟫ ∂μ := by
    have h1 : Integrable (fun ω ↦ ⟪gradF (uBar ω), GBar ω⟫) μ :=
      inner_bilin_integrable hgradF_uBar_L2 hgradBar_L2
    have h2 : Integrable (fun ω ↦ ⟪gradF (uBar ω), ξBar ω⟫) μ :=
      inner_bilin_integrable hgradF_uBar_L2 hξBar_L2
    calc
      ∫ ω, ⟪gradF (uBar ω), GBar ω + ξBar ω⟫ ∂μ
        = ∫ ω, (⟪gradF (uBar ω), GBar ω⟫ + ⟪gradF (uBar ω), ξBar ω⟫) ∂μ := by
            congr 1; ext ω; exact inner_add_right _ _ _
      _ = ∫ ω, ⟪gradF (uBar ω), GBar ω⟫ ∂μ + ∫ ω, ⟪gradF (uBar ω), ξBar ω⟫ ∂μ :=
            integral_add h1 h2
      _ = ∫ ω, ⟪gradF (uBar ω), GBar ω⟫ ∂μ := by
            rw [horth_ξBar hgradF_meas hgradF_uBar_L2, add_zero]
  have hG_sq_int : Integrable (fun ω ↦ ‖GBar ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hgradBar_L2.aestronglyMeasurable).1 hgradBar_L2
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξBar ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hξBar_L2.aestronglyMeasurable).1 hξBar_L2
  have hnorm_split :
      ∫ ω, ‖GBar ω + ξBar ω‖ ^ 2 ∂μ =
        ∫ ω, ‖GBar ω‖ ^ 2 ∂μ + ∫ ω, ‖ξBar ω‖ ^ 2 ∂μ := by
    have hcross_int : Integrable (fun ω ↦ 2 * ⟪GBar ω, ξBar ω⟫) μ :=
      (inner_bilin_integrable hgradBar_L2 hξBar_L2).const_mul 2
    have h12 : Integrable (fun ω ↦ ‖GBar ω‖ ^ 2 + 2 * ⟪GBar ω, ξBar ω⟫) μ :=
      hG_sq_int.add hcross_int
    calc
      ∫ ω, ‖GBar ω + ξBar ω‖ ^ 2 ∂μ
        = ∫ ω, ((‖GBar ω‖ ^ 2 + 2 * ⟪GBar ω, ξBar ω⟫) + ‖ξBar ω‖ ^ 2) ∂μ := by
            congr 1; ext ω; exact norm_add_sq_real (GBar ω) (ξBar ω)
      _ = (∫ ω, ‖GBar ω‖ ^ 2 ∂μ + ∫ ω, 2 * ⟪GBar ω, ξBar ω⟫ ∂μ) + ∫ ω, ‖ξBar ω‖ ^ 2 ∂μ := by
            rw [integral_add h12 hξ_sq_int, integral_add hG_sq_int hcross_int]
      _ = ∫ ω, ‖GBar ω‖ ^ 2 ∂μ + ∫ ω, ‖ξBar ω‖ ^ 2 ∂μ := by
            rw [integral_const_mul, horth_ξBar hGBar_meas hgradBar_L2, mul_zero, add_zero]
  -- Step 3: Client noise variance sum via Bienaymé orthogonality across Uinv
  have hnoise_sum :
      ∫ ω, ‖ξBar ω‖ ^ 2 ∂μ ≤ ∑ u ∈ Uinv, (m u) ^ 2 * σ ^ 2 := by
    have hξBar_eq : (fun ω ↦ ‖ξBar ω‖ ^ 2) = fun ω ↦ ‖∑ u ∈ Uinv, m u • ξ u ω‖ ^ 2 := by
      ext ω; rw [show ξBar ω = weightedModelAvg Uinv m (fun u ↦ ξ u ω) from rfl,
        weightedModelAvg_def]
    rw [hξBar_eq, TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero]
    · refine Finset.sum_le_sum fun u hu ↦ ?_
      have hsmul_sq :
          (fun ω ↦ ‖m u • ξ u ω‖ ^ 2) = fun ω ↦ (m u) ^ 2 * ‖ξ u ω‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hsmul_sq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hvar t u hu) (sq_nonneg (m u))
    · intro u hu v hv
      exact inner_bilin_integrable
        (show MemLp (fun ω ↦ m u • ξ u ω) 2 μ from (hξ_L2 u hu).const_smul (m u))
        (show MemLp (fun ω ↦ m v • ξ v ω) 2 μ from (hξ_L2 v hv).const_smul (m v))
    · intro u hu v hv huv
      have hsc :
          (fun ω ↦ ⟪m u • ξ u ω, m v • ξ v ω⟫) =
            fun ω ↦ (m u * m v) * ⟪ξ u ω, ξ v ω⟫ := by
        ext ω
        rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
      rw [hsc, integral_const_mul, horth t hu hv huv, mul_zero]
  -- Step 4: Polarization identity on ⟪gradF (uBar ω), GBar ω⟫ and consensus drift bound
  have hgradF_sq_int : Integrable (fun ω ↦ ‖gradF (uBar ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hgradF_uBar_L2.aestronglyMeasurable).1 hgradF_uBar_L2
  have hdiff_sq_int : Integrable (fun ω ↦ ‖gradF (uBar ω) - GBar ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hgradF_uBar_L2.sub hgradBar_L2).aestronglyMeasurable).1
      (hgradF_uBar_L2.sub hgradBar_L2)
  have hpolar :
      ∫ ω, ⟪gradF (uBar ω), GBar ω⟫ ∂μ =
        (1 / 2 : ℝ) * ∫ ω, ‖gradF (uBar ω)‖ ^ 2 ∂μ +
          (1 / 2 : ℝ) * ∫ ω, ‖GBar ω‖ ^ 2 ∂μ -
          (1 / 2 : ℝ) * ∫ ω, ‖gradF (uBar ω) - GBar ω‖ ^ 2 ∂μ := by
    have hpt_pol : ∀ ω, ⟪gradF (uBar ω), GBar ω⟫ =
        (1 / 2 : ℝ) * ‖gradF (uBar ω)‖ ^ 2 + (1 / 2 : ℝ) * ‖GBar ω‖ ^ 2 -
          (1 / 2 : ℝ) * ‖gradF (uBar ω) - GBar ω‖ ^ 2 := by
      intro ω
      have hsub := norm_sub_sq_real (gradF (uBar ω)) (GBar ω)
      linarith
    have ha : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖gradF (uBar ω)‖ ^ 2) μ :=
      hgradF_sq_int.const_mul (1 / 2)
    have hb : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖GBar ω‖ ^ 2) μ :=
      hG_sq_int.const_mul (1 / 2)
    have hc : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖gradF (uBar ω) - GBar ω‖ ^ 2) μ :=
      hdiff_sq_int.const_mul (1 / 2)
    have hab : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖gradF (uBar ω)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖GBar ω‖ ^ 2) μ := ha.add hb
    simp_rw [hpt_pol]
    rw [integral_sub hab hc, integral_add ha hb,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hcons_int : Integrable (fun ω ↦ consensusDeviation Uinv m (fun u ↦ w t u ω)) μ := by
    have hfn :
        (fun ω ↦ consensusDeviation Uinv m (fun u ↦ w t u ω)) =
          fun ω ↦ ∑ u ∈ Uinv, m u * ‖w t u ω - uBar ω‖ ^ 2 := by
      ext ω; exact consensusDeviation_def Uinv m _
    rw [hfn]
    refine integrable_finsetSum Uinv fun u hu ↦ ?_
    have hsub_L2 : MemLp (fun ω ↦ w t u ω - uBar ω) 2 μ := (hw_L2 t u hu).sub huBar_L2
    exact ((memLp_two_iff_integrable_sq_norm hsub_L2.aestronglyMeasurable).1 hsub_L2).const_mul _
  have hdrift_le :
      ∫ ω, ‖gradF (uBar ω) - GBar ω‖ ^ 2 ∂μ ≤
        L ^ 2 * ∫ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hdiff_sq_int (hcons_int.const_mul (L ^ 2)) fun ω ↦ ?_
    have hvec :
        gradF (uBar ω) - GBar ω =
          weightedModelAvg Uinv m (fun u ↦ gradFu u (uBar ω) - gradFu u (w t u ω)) := by
      simp only [gradF, GBar, weightedModelAvg_def, smul_sub, Finset.sum_sub_distrib]
    rw [hvec]
    calc
      ‖weightedModelAvg Uinv m (fun u ↦ gradFu u (uBar ω) - gradFu u (w t u ω))‖ ^ 2
        ≤ ∑ u ∈ Uinv, m u * ‖gradFu u (uBar ω) - gradFu u (w t u ω)‖ ^ 2 :=
          norm_weightedModelAvg_sq_le hm_nonneg hm_sum _
      _ ≤ ∑ u ∈ Uinv, m u * (L * ‖uBar ω - w t u ω‖) ^ 2 := by
          refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (hm_nonneg u hu)
          exact pow_le_pow_left₀ (norm_nonneg _) ((hsmooth u hu).lipschitz (uBar ω) (w t u ω)) 2
      _ = L ^ 2 * consensusDeviation Uinv m (fun u ↦ w t u ω) := by
          rw [consensusDeviation_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [norm_sub_rev (uBar ω) (w t u ω)]
          ring
  -- Combine all four steps
  have hQ_eq : ∫ ω, ‖GBar ω‖ ^ 2 ∂μ = expectedGradNormSq μ Uinv m gradFu (w t) :=
    (expectedGradNormSq_def μ Uinv m gradFu (w t)).symm
  rw [hinner_split, hnorm_split, hpolar, hQ_eq] at hstep1
  have hnoise_scaled :
      (lr ^ 2 * L / 2) * ∫ ω, ‖ξBar ω‖ ^ 2 ∂μ ≤
        (lr ^ 2 * L / 2) * (∑ u ∈ Uinv, (m u) ^ 2 * σ ^ 2) :=
    mul_le_mul_of_nonneg_left hnoise_sum (by positivity)
  have hdrift_scaled :
      (lr / 2) * ∫ ω, ‖gradF (uBar ω) - GBar ω‖ ^ 2 ∂μ ≤
        (lr * L ^ 2 / 2) * ∫ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left hdrift_le (show 0 ≤ lr / 2 by positivity)
    linarith
  linarith

/-- **Expected One-Step Descent:** since `0 ≤ m u` and `∑ u ∈ Uinv, m u = 1` imply `(m u) ^ 2 ≤ m u`
for every `u ∈ Uinv`, `expected_descent_tight` implies the one-step expected descent bound with
linear weight factors `∑ u ∈ Uinv, m u * σ ^ 2`. -/
theorem expected_descent_lemma {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uinv : Finset U} {m : U → ℝ} (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u)
    (hm_sum : ∑ u ∈ Uinv, m u = 1)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 ≤ lr) (t : ℕ)
    {uBarNext : Ω → E}
    (hevol : ∀ ω, uBarNext ω =
      weightedModelAvg Uinv m (fun u ↦ w t u ω) -
        lr • weightedModelAvg Uinv m (fun u ↦ g t u ω)) :
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    let uBar := fun ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
    ∫ ω, F (uBarNext ω) ∂μ - ∫ ω, F (uBar ω) ∂μ ≤
      -(lr / 2) * ∫ ω, ‖gradF (uBar ω)‖ ^ 2 ∂μ +
        (lr ^ 2 * L / 2) * (∑ u ∈ Uinv, m u * σ ^ 2) -
        (lr / 2) * (1 - lr * L) * expectedGradNormSq μ Uinv m gradFu (w t) +
        (lr * L ^ 2 / 2) * ∫ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) ∂μ := by
  intro F gradF uBar
  have htight :=
    expected_descent_tight hm_nonneg hm_sum hL hsmooth hnoise hlr t hevol
  have hm_sq_le : ∑ u ∈ Uinv, (m u) ^ 2 * σ ^ 2 ≤ ∑ u ∈ Uinv, m u * σ ^ 2 := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hmu_le_one : m u ≤ 1 := by
      rw [← hm_sum]
      exact Finset.single_le_sum (fun v hv ↦ hm_nonneg v hv) hu
    have hsq : (m u) ^ 2 ≤ m u := by
      rw [sq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hmu_le_one (hm_nonneg u hu)
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg σ)
  have hscale :
      (lr ^ 2 * L / 2) * (∑ u ∈ Uinv, (m u) ^ 2 * σ ^ 2) ≤
        (lr ^ 2 * L / 2) * (∑ u ∈ Uinv, m u * σ ^ 2) :=
    mul_le_mul_of_nonneg_left hm_sq_le (by positivity)
  linarith

/-! ### Full-Dissemination Single-Step Bound and Ergodic Convergence -/

/-- **Full-Dissemination Single-Step Gradient Bound:** under full model dissemination at step `t`
(`∀ u ∈ Uinv, ∀ ω, w t u ω = uBar t ω`) and `0 < lr`, the consensus deviation vanishes and
dividing `expected_descent_lemma` by `lr / 2` bounds `∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ`. -/
theorem single_step_grad_sq_bound {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uinv : Finset U} {m : U → ℝ} (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u)
    (hm_sum : ∑ u ∈ Uinv, m u = 1)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 < lr) (t : ℕ)
    (hdiss : ∀ u ∈ Uinv, ∀ ω, w t u ω = weightedModelAvg Uinv m (fun v ↦ w t v ω))
    {uBarNext : Ω → E}
    (hevol : ∀ ω, uBarNext ω =
      weightedModelAvg Uinv m (fun u ↦ w t u ω) -
        lr • weightedModelAvg Uinv m (fun u ↦ g t u ω)) :
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    let uBar := fun ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
    ∫ ω, ‖gradF (uBar ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (uBar ω) ∂μ - ∫ ω, F (uBarNext ω) ∂μ) / lr +
        lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) -
        (1 - lr * L) * expectedGradNormSq μ Uinv m gradFu (w t) := by
  intro F gradF uBar
  have hlem := expected_descent_lemma hm_nonneg hm_sum hL hsmooth hnoise hlr.le t hevol
  have hcons_zero : ∀ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) = 0 :=
    fun ω ↦ consensusDeviation_eq_zero_of_eq hm_sum fun u hu ↦ hdiss u hu ω
  simp_rw [hcons_zero, integral_zero, mul_zero, add_zero] at hlem
  have hrearr :
      (∫ ω, ‖gradF (uBar ω)‖ ^ 2 ∂μ) * (lr / 2) ≤
        (2 * (∫ ω, F (uBar ω) ∂μ - ∫ ω, F (uBarNext ω) ∂μ) / lr +
          lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) -
          (1 - lr * L) * expectedGradNormSq μ Uinv m gradFu (w t)) * (lr / 2) := by
    have hident :
        (2 * (∫ ω, F (uBar ω) ∂μ - ∫ ω, F (uBarNext ω) ∂μ) / lr +
            lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) -
            (1 - lr * L) * expectedGradNormSq μ Uinv m gradFu (w t)) * (lr / 2) =
          (∫ ω, F (uBar ω) ∂μ - ∫ ω, F (uBarNext ω) ∂μ) +
            (lr ^ 2 * L / 2) * (∑ u ∈ Uinv, m u * σ ^ 2) -
            (lr / 2) * (1 - lr * L) * expectedGradNormSq μ Uinv m gradFu (w t) := by
      generalize (∑ u ∈ Uinv, m u * σ ^ 2) = S
      field_simp [hlr.ne']
    linarith
  exact le_of_mul_le_mul_right hrearr (by positivity)

/-- **Cesàro / Ergodic `T`-Step Convergence Rate:** for `0 < T`, `0 < lr`, `0 ≤ 1 - lr * L`, and
full inter-UAV dissemination before each global round `t < T`, the average expected squared gradient
norm over `0 ≤ t < T` satisfies the `O(1 / (lr * T)) + O(lr * L * σ ^ 2)` bound. -/
theorem ergodic_convergence_bound {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uinv : Finset U} {m : U → ℝ} (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u)
    (hm_sum : ∑ u ∈ Uinv, m u = 1)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 < lr) (hlrL : 0 ≤ 1 - lr * L)
    {T : ℕ} (hT : 0 < T)
    (hdiss : ∀ t < T, ∀ u ∈ Uinv, ∀ ω,
      w t u ω = weightedModelAvg Uinv m (fun v ↦ w t v ω))
    (hevol : ∀ t < T, ∀ ω,
      weightedModelAvg Uinv m (fun u ↦ w (t + 1) u ω) =
        weightedModelAvg Uinv m (fun u ↦ w t u ω) -
          lr • weightedModelAvg Uinv m (fun u ↦ g t u ω)) :
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    let uBar := fun t ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
    ((T : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / (lr * (T : ℝ)) +
        lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) := by
  intro F gradF uBar
  have hstep : ∀ t ∈ Finset.range T,
      ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, F (uBar t ω) ∂μ - ∫ ω, F (uBar (t + 1) ω) ∂μ) / lr +
          lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hs := single_step_grad_sq_bound hm_nonneg hm_sum hL hsmooth hnoise hlr t
      (hdiss t ht) (hevol t ht)
    have hQ_nonneg : 0 ≤ expectedGradNormSq μ Uinv m gradFu (w t) := by
      rw [expectedGradNormSq_def]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop : 0 ≤ (1 - lr * L) * expectedGradNormSq μ Uinv m gradFu (w t) :=
      mul_nonneg hlrL hQ_nonneg
    linarith
  have hsum :
      ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / lr +
          (T : ℝ) * (lr * L * (∑ u ∈ Uinv, m u * σ ^ 2)) := by
    have htele :
        (∑ t ∈ Finset.range T,
            (2 * (∫ ω, F (uBar t ω) ∂μ - ∫ ω, F (uBar (t + 1) ω) ∂μ) / lr +
              lr * L * (∑ u ∈ Uinv, m u * σ ^ 2))) =
          2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / lr +
            (T : ℝ) * (lr * L * (∑ u ∈ Uinv, m u * σ ^ 2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      have htel :
          (∑ t ∈ Finset.range T, (∫ ω, F (uBar t ω) ∂μ - ∫ ω, F (uBar (t + 1) ω) ∂μ)) =
            ∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ := by
        simpa using Finset.sum_range_sub' (fun t ↦ ∫ ω, F (uBar t ω) ∂μ) T
      rw [← htel, Finset.mul_sum, Finset.sum_div]
    exact (Finset.sum_le_sum hstep).trans_eq htele
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  calc
    ((T : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ
      ≤ ((T : ℝ))⁻¹ * (2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / lr +
          (T : ℝ) * (lr * L * (∑ u ∈ Uinv, m u * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hT_pos.le)
    _ = 2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / (lr * (T : ℝ)) +
          lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) := by
        generalize (∑ u ∈ Uinv, m u * σ ^ 2) = S
        field_simp [hlr.ne', hT_pos.ne']

/-- **Minimum-Iterate Stationarity Corollary:** under the hypotheses of
`ergodic_convergence_bound`, there exists at least one global round `t < T` achieving the ergodic
rate bound. -/
theorem exists_min_iterate_grad_sq_bound {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uinv : Finset U} {m : U → ℝ} (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u)
    (hm_sum : ∑ u ∈ Uinv, m u = 1)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 < lr) (hlrL : 0 ≤ 1 - lr * L)
    {T : ℕ} (hT : 0 < T)
    (hdiss : ∀ t < T, ∀ u ∈ Uinv, ∀ ω,
      w t u ω = weightedModelAvg Uinv m (fun v ↦ w t v ω))
    (hevol : ∀ t < T, ∀ ω,
      weightedModelAvg Uinv m (fun u ↦ w (t + 1) u ω) =
        weightedModelAvg Uinv m (fun u ↦ w t u ω) -
          lr • weightedModelAvg Uinv m (fun u ↦ g t u ω)) :
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    let uBar := fun t ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
    ∃ t < T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / (lr * (T : ℝ)) +
        lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) := by
  intro F gradF uBar
  have herg := ergodic_convergence_bound hm_nonneg hm_sum hL hsmooth hnoise hlr hlrL hT hdiss hevol
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.2 hT.ne'
  obtain ⟨tMin, htMin_mem, htMin_le⟩ :=
    Finset.exists_min_image (Finset.range T) (fun t ↦ ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ) hne
  refine ⟨tMin, Finset.mem_range.1 htMin_mem, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have havg_ge :
      ∫ ω, ‖gradF (uBar tMin ω)‖ ^ 2 ∂μ ≤
        ((T : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ := by
    have hsum_ge :
        (T : ℝ) * ∫ ω, ‖gradF (uBar tMin ω)‖ ^ 2 ∂μ ≤
          ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum fun t ht ↦ htMin_le t ht
    calc
      ∫ ω, ‖gradF (uBar tMin ω)‖ ^ 2 ∂μ
        = ((T : ℝ))⁻¹ * ((T : ℝ) * ∫ ω, ‖gradF (uBar tMin ω)‖ ^ 2 ∂μ) := by
            field_simp [hT_pos.ne']
      _ ≤ ((T : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hT_pos.le)
  exact havg_ge.trans herg

/-! ### End-to-End Hierarchical FedMoD Convergence -/

/-- **End-to-End Hierarchical FedMoD Convergence:** suppose participating devices `Uinv` are
partitioned into pairwise disjoint UAV clusters `Uk k` (`k ∈ Finset.univ`) with hierarchical sample
weights `m u = mTilde k * mHat k u`, start from a shared initial model `w₀`, update locally via
`localSGDStep lr`, aggregate locally at each UAV `k`, disseminate cluster aggregates until some UAV
`k₀ t` attains `HasAllModels (H_end t (k₀ t))`, and broadcast that global aggregate back to every
user `u ∈ Uinv`. Then full consensus holds at every round `t < T` and the `T`-step ergodic expected
squared gradient norm bound follows directly from `ergodic_convergence_bound`. -/
theorem fedMoD_alg1_ergodic_convergence {K U Ω E : Type*} [Fintype K] [DecidableEq U]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uk : K → Finset U} {Uinv : Finset U}
    (hdisj : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint Uk)
    (hpart : Finset.univ.biUnion Uk = Uinv)
    {mTilde : K → ℝ} {mHat : K → U → ℝ} {m : U → ℝ}
    (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u) (hm_sum : ∑ u ∈ Uinv, m u = 1)
    (hm_factor : ∀ k : K, ∀ u ∈ Uk k, m u = mTilde k * mHat k u)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 < lr) (hlrL : 0 ≤ 1 - lr * L) {T : ℕ} (hT : 0 < T)
    {w₀ : Ω → E} (hinit : ∀ u ∈ Uinv, ∀ ω, w 0 u ω = w₀ ω)
    {H_end : ℕ → K → Finset K} {k₀ : ℕ → K}
    (hdiss_all : ∀ t < T, HasAllModels (H_end t (k₀ t)))
    (hbroadcast : ∀ t < T, ∀ u ∈ Uinv, ∀ ω,
      w (t + 1) u ω = weightedModelAvg (H_end t (k₀ t)) mTilde
        (fun k ↦ weightedModelAvg (Uk k) (mHat k)
          (fun u' ↦ localSGDStep lr (w t u' ω) (g t u' ω)))) :
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    let uBar := fun t ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
    (∀ t < T, ∀ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) = 0) ∧
      ((T : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / (lr * (T : ℝ)) +
          lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) := by
  have hconst_avg : ∀ (fn : U → E) (c : E),
      (∀ u ∈ Uinv, fn u = c) → weightedModelAvg Uinv m fn = c := by
    intro fn c hfn
    rw [weightedModelAvg_def]
    calc
      ∑ u ∈ Uinv, m u • fn u = ∑ u ∈ Uinv, m u • c :=
        Finset.sum_congr rfl fun u hu ↦ by rw [hfn u hu]
      _ = (∑ u ∈ Uinv, m u) • c := Finset.sum_smul.symm
      _ = c := by rw [hm_sum, one_smul]
  let gStep : ℕ → Ω → E := fun t ω ↦
    weightedModelAvg Uinv m (fun u' ↦ localSGDStep lr (w t u' ω) (g t u' ω))
  have hpost : ∀ t < T, ∀ u ∈ Uinv, ∀ ω, w (t + 1) u ω = gStep t ω := by
    intro t ht u hu ω
    rw [hbroadcast t ht u hu ω, hasAllModels_iff.1 (hdiss_all t ht)]
    exact hierarchical_model_aggregation hdisj hpart (fun k _ u' hu' ↦ hm_factor k u' hu') _
  have hdiss : ∀ t < T, ∀ u ∈ Uinv, ∀ ω,
      w t u ω = weightedModelAvg Uinv m (fun v ↦ w t v ω) := by
    intro t ht u hu ω
    cases t with
    | zero =>
      rw [hinit u hu ω, hconst_avg _ (w₀ ω) fun v hv ↦ hinit v hv ω]
    | succ s =>
      have hs : s < T := Nat.lt_of_succ_lt ht
      rw [hpost s hs u hu ω, hconst_avg _ (gStep s ω) fun v hv ↦ hpost s hs v hv ω]
  have hevol : ∀ t < T, ∀ ω,
      weightedModelAvg Uinv m (fun u ↦ w (t + 1) u ω) =
        weightedModelAvg Uinv m (fun u ↦ w t u ω) -
          lr • weightedModelAvg Uinv m (fun u ↦ g t u ω) := by
    intro t ht ω
    rw [hconst_avg _ (gStep t ω) fun v hv ↦ hpost t ht v hv ω]
    exact weightedModelAvg_localSGDStep Uinv m lr (fun u' ↦ w t u' ω) (fun u' ↦ g t u' ω)
  exact ⟨fun t ht ω ↦ consensusDeviation_eq_zero_of_eq hm_sum fun u hu ↦ hdiss t ht u hu ω,
    ergodic_convergence_bound hm_nonneg hm_sum hL hsmooth hnoise hlr hlrL hT hdiss hevol⟩

/-- **Complete-Graph Hierarchical FedMoD Convergence:** specialization of
`fedMoD_alg1_ergodic_convergence` in which the dissemination phase executes `Fintype.card K`
rounds of `seqBroadcastState` on `(⊤ : SimpleGraph K)` along an enumeration
`e : Fin (Fintype.card K) ≃ K` (`hasAllModels_seqBroadcastState_top`). -/
theorem fedMoD_alg1_complete_graph_convergence {K U Ω E : Type*} [Fintype K] [DecidableEq K]
    [DecidableEq U] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uk : K → Finset U} {Uinv : Finset U}
    (hdisj : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint Uk)
    (hpart : Finset.univ.biUnion Uk = Uinv)
    {mTilde : K → ℝ} {mHat : K → U → ℝ} {m : U → ℝ}
    (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u) (hm_sum : ∑ u ∈ Uinv, m u = 1)
    (hm_factor : ∀ k : K, ∀ u ∈ Uk k, m u = mTilde k * mHat k u)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 < lr) (hlrL : 0 ≤ 1 - lr * L) {T : ℕ} (hT : 0 < T)
    {w₀ : Ω → E} (hinit : ∀ u ∈ Uinv, ∀ ω, w 0 u ω = w₀ ω)
    (e : Fin (Fintype.card K) ≃ K) (k₀ : K)
    (hbroadcast : ∀ t < T, ∀ u ∈ Uinv, ∀ ω,
      w (t + 1) u ω = weightedModelAvg
        (seqBroadcastState (⊤ : SimpleGraph K) initKnownModels (List.ofFn e) k₀) mTilde
        (fun k ↦ weightedModelAvg (Uk k) (mHat k)
          (fun u' ↦ localSGDStep lr (w t u' ω) (g t u' ω)))) :
    (∀ t < T, ∀ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) = 0) ∧
      ((T : ℝ))⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖weightedModelAvg Uinv m
            (fun u ↦ gradFu u (weightedModelAvg Uinv m (fun v ↦ w t v ω)))‖ ^ 2 ∂μ ≤
        2 * (∫ ω, weightedLoss Uinv m Fu (weightedModelAvg Uinv m (fun u ↦ w 0 u ω)) ∂μ -
            ∫ ω, weightedLoss Uinv m Fu (weightedModelAvg Uinv m (fun u ↦ w T u ω)) ∂μ) /
          (lr * (T : ℝ)) + lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) :=
  fedMoD_alg1_ergodic_convergence hdisj hpart hm_nonneg hm_sum hm_factor hL hsmooth hnoise hlr
    hlrL hT hinit (fun _ _ ↦ (hasAllModels_seqBroadcastState_top e k₀).2.1) hbroadcast

/-- **Five-UAV Figure 3 Hierarchical FedMoD Convergence:** specialization of
`fedMoD_alg1_ergodic_convergence` to `K = Fin 5` using the five-UAV dissemination trajectory
`fig3State 5 1` (`fig3_uav2_hasAllModels.1`). -/
theorem fedMoD_alg1_fig3_convergence {U Ω E : Type*} [DecidableEq U]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Uk : Fin 5 → Finset U} {Uinv : Finset U}
    (hdisj : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint Uk)
    (hpart : Finset.univ.biUnion Uk = Uinv)
    {mTilde : Fin 5 → ℝ} {mHat : Fin 5 → U → ℝ} {m : U → ℝ}
    (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u) (hm_sum : ∑ u ∈ Uinv, m u = 1)
    (hm_factor : ∀ k : Fin 5, ∀ u ∈ Uk k, m u = mTilde k * mHat k u)
    {Fu : U → E → ℝ} {gradFu : U → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    {w g : ℕ → U → Ω → E} {σ : ℝ}
    (hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ)
    {lr : ℝ} (hlr : 0 < lr) (hlrL : 0 ≤ 1 - lr * L) {T : ℕ} (hT : 0 < T)
    {w₀ : Ω → E} (hinit : ∀ u ∈ Uinv, ∀ ω, w 0 u ω = w₀ ω)
    (hbroadcast : ∀ t < T, ∀ u ∈ Uinv, ∀ ω,
      w (t + 1) u ω = weightedModelAvg (fig3State 5 1) mTilde
        (fun k ↦ weightedModelAvg (Uk k) (mHat k)
          (fun u' ↦ localSGDStep lr (w t u' ω) (g t u' ω)))) :
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    let uBar := fun t ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
    (∀ t < T, ∀ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) = 0) ∧
      ((T : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar T ω) ∂μ) / (lr * (T : ℝ)) +
          lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) :=
  fedMoD_alg1_ergodic_convergence (K := Fin 5) (H_end := fun _ ↦ fig3State 5)
    (k₀ := fun _ ↦ (1 : Fin 5)) hdisj hpart hm_nonneg hm_sum hm_factor hL hsmooth hnoise hlr hlrL
    hT hinit (fun _ _ ↦ fig3_uav2_hasAllModels.1) hbroadcast

end Papers.arxiv_2303_00032
