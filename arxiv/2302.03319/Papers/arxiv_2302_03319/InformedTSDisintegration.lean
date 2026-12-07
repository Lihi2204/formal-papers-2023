module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v4), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.InformedTSModel
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Bayes Posterior Disintegration and Sub-Gaussianity for iTS

Formalizes the inductive Bayes posterior disintegration (`algorithm.tex`, Eq.
`eqn:posterior_update`, and `theory.tex` §4.3) and posterior coordinate $1$-sub-Gaussianity for
`InformedTSGaussianModel` from Botao Hao, Rahul Jain, Tor Lattimore, Benjamin Van Roy, and Zheng
Wen, *"Leveraging Demonstrations to Improve Online Learning: Quality Matters"*
(`arXiv:2302.03319v4`).

## Main declarations

- `Papers.«arxiv-2302.03319».InformedTSDisintegrationData`: minimal generative-law data (without
  requiring `hprob_match`) sufficient for the inductive Bayes posterior disintegration.
- `Papers.«arxiv-2302.03319».condDistrib_theta_history_zero`: base-case ($k = 0$) Bayes posterior
  disintegration $\mathrm{condDistrib}(\theta \mid H_0) = \mathrm{itsPosteriorKernel}$ a.e.
- `Papers.«arxiv-2302.03319».condDistrib_theta_history_ae_eq_itsPosteriorKernel`: inductive Bayes
  posterior disintegration $\mathrm{condDistrib}(\theta \mid H_k) = \mathrm{itsPosteriorKernel}$
  a.e. for all rounds $0 \le k \le T$.
- `Papers.«arxiv-2302.03319».hasSubgaussianMGF_posterior_coord_of_model`: $1$-sub-Gaussianity of
  every coordinate $\theta_a$ under $\mathrm{condDistrib}(\theta \mid H_t)$.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory

section DisintegrationData

/-- Generative-law data (without `optArmFn` or `hprob_match`) sufficient for the inductive Bayes
posterior disintegration of $\theta$ given $H_k$. -/
structure InformedTSDisintegrationData (K N T : ℕ) (β lam : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] where
  hK : 1 ≤ K
  hlam : 0 < lam
  hΩ_std : StandardBorelSpace Ω := by infer_instance
  /-- True bandit parameter vector $\theta \sim \mathcal{N}(0, I_K)$. -/
  θ : Ω → EuclideanSpace ℝ (Fin K)
  hθ_meas : Measurable θ
  /-- Expert parameter vector $\vartheta = \theta + \delta$. -/
  ϑ : Ω → EuclideanSpace ℝ (Fin K)
  hϑ_meas : Measurable ϑ
  /-- Offline demonstration actions $\tilde{A}_1, \dots, \tilde{A}_N$. -/
  demoActions : Fin N → Ω → Fin K
  hdemo_meas : ∀ n : Fin N, Measurable (demoActions n)
  /-- Offline demonstration rewards $\tilde{R}_1, \dots, \tilde{R}_N$. -/
  demoRewards : Fin N → Ω → ℝ
  hdemo_rew_meas : ∀ n : Fin N, Measurable (demoRewards n)
  /-- Online Thompson Sampling actions $A_0, \dots, A_{T-1}$. -/
  act : Fin T → Ω → Fin K
  hact_meas : ∀ t : Fin T, Measurable (act t)
  /-- Online observed rewards $R_0, \dots, R_{T-1}$. -/
  rew : Fin T → Ω → ℝ
  hrew_meas : ∀ t : Fin T, Measurable (rew t)
  hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P
  hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P
  hϑ_diff_indep : IndepFun θ (fun ω ↦ ϑ ω - θ ω) P
  hϑ_diff_law : ∀ i : Fin K,
    HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P
  hϑ_diff_iIndep : iIndepFun (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) P
  hdemo_cond : ∀ (E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))),
    MeasurableSet E → ∀ (a : Fin N → Fin K),
      P.real {ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
        ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' E,
          ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (a n) ∂P
  hdemo_noise_law : HasLaw (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P
  hdemo_noise_indep : IndepFun (fun ω ↦ (θ ω, ϑ ω, fun n ↦ demoActions n ω))
    (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω)) P
  hact_cond_indep : ∀ t : Fin T,
    have := hΩ_std
    θ ⟂ᵢ[
      historyWithOffline (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
        (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt),
      measurable_historyWithOffline
        ((Measurable.of_eval hdemo_meas).prodMk (Measurable.of_eval hdemo_rew_meas))
        (fun s ↦ (hact_meas s).prodMk (hrew_meas s)) t.val (le_of_lt t.isLt); P]
      (act t)
  honline_noise_law : ∀ t : Fin T,
    HasLaw (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) (gaussianReal 0 1) P
  honline_noise_indep : ∀ t : Fin T,
    IndepFun
      (fun ω ↦ (historyWithOffline
        (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
        (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt) ω,
        θ ω, ϑ ω, act t ω))
      (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) P

namespace InformedTSDisintegrationData

variable {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Dataset $\mathcal{D}_k = (\mathcal{D}_0, \{(A_s, R_s)\}_{s < k})$ available before round $k$. -/
@[expose] def history (M : InformedTSDisintegrationData K N T β lam P) (k : ℕ) (hk : k ≤ T)
    (ω : Ω) : ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ) :=
  historyWithOffline (fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω))
    (fun s ω ↦ (M.act s ω, M.rew s ω)) k hk ω

lemma history_def (M : InformedTSDisintegrationData K N T β lam P) (k : ℕ) (hk : k ≤ T) :
    M.history k hk = historyWithOffline
      (fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω))
      (fun s ω ↦ (M.act s ω, M.rew s ω)) k hk := rfl

@[simp]
lemma history_apply (M : InformedTSDisintegrationData K N T β lam P) (k : ℕ) (hk : k ≤ T)
    (ω : Ω) :
    M.history k hk ω =
      ((fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω),
        fun j : Fin k ↦ (M.act ⟨j.val, j.isLt.trans_le hk⟩ ω,
          M.rew ⟨j.val, j.isLt.trans_le hk⟩ ω)) := by
  simp [history_def, historyWithOffline_def]

@[fun_prop]
lemma measurable_history (M : InformedTSDisintegrationData K N T β lam P) (k : ℕ) (hk : k ≤ T) :
    Measurable (M.history k hk) := by
  rw [history_def]
  exact measurable_historyWithOffline
    ((Measurable.of_eval M.hdemo_meas).prodMk (Measurable.of_eval M.hdemo_rew_meas))
    (fun s ↦ (M.hact_meas s).prodMk (M.hrew_meas s)) k hk

/-- Online reward noise $\eta_t = R_t - \theta_{A_t}$ at round $t$. -/
@[expose] def onlineNoise (M : InformedTSDisintegrationData K N T β lam P) (t : Fin T)
    (ω : Ω) : ℝ :=
  M.rew t ω - (M.θ ω).ofLp (M.act t ω)

lemma onlineNoise_def (M : InformedTSDisintegrationData K N T β lam P) (t : Fin T) :
    M.onlineNoise t = fun ω ↦ M.rew t ω - (M.θ ω).ofLp (M.act t ω) := rfl

@[simp]
lemma onlineNoise_apply (M : InformedTSDisintegrationData K N T β lam P) (t : Fin T) (ω : Ω) :
    M.onlineNoise t ω = M.rew t ω - (M.θ ω).ofLp (M.act t ω) := rfl

end InformedTSDisintegrationData

/-- Extract `InformedTSDisintegrationData` from `InformedTSGaussianModel`. -/
@[expose] def InformedTSGaussianModel.toDisintegrationData {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSGaussianModel K N T β lam P) :
    InformedTSDisintegrationData K N T β lam P where
  hK := M.hK
  hlam := M.hlam
  hΩ_std := M.hΩ_std
  θ := M.θ
  hθ_meas := M.hθ_meas
  ϑ := M.ϑ
  hϑ_meas := M.hϑ_meas
  demoActions := M.demoActions
  hdemo_meas := M.hdemo_meas
  demoRewards := M.demoRewards
  hdemo_rew_meas := M.hdemo_rew_meas
  act := M.act
  hact_meas := M.hact_meas
  rew := M.rew
  hrew_meas := M.hrew_meas
  hθ_law := M.hθ_law
  hθ_indep := M.hθ_indep
  hϑ_diff_indep := M.hϑ_diff_indep
  hϑ_diff_law := M.hϑ_diff_law
  hϑ_diff_iIndep := M.hϑ_diff_iIndep
  hdemo_cond := M.hdemo_cond
  hdemo_noise_law := M.hdemo_noise_law
  hdemo_noise_indep := M.hdemo_noise_indep
  hact_cond_indep := fun t ↦
    have := M.hΩ_std
    (M.act_condIndepFun t).comp measurable_fst measurable_id
  honline_noise_law := M.honline_noise_law
  honline_noise_indep := fun t ↦
    (M.honline_noise_indep t).comp
      (φ := fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.2))
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.snd)))
      measurable_id

end DisintegrationData

section MeasurabilityHelpers

private lemma lintegral_finset_sum_local {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hsum_m : Measurable (fun x ↦ ∑ i ∈ s, f i x) :=
        Finset.measurable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_softmax_prod_euc {K N : ℕ} (β : ℝ) (dA : Fin N → Fin K) :
    Measurable (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n))) := by
  refine ENNReal.continuous_ofReal.measurable.comp
    (Finset.measurable_prod Finset.univ fun n _ ↦ ?_)
  simp_rw [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_euc_ofLp_local (dA n)))).div
    (Finset.measurable_sum Finset.univ fun b _ ↦
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_euc_ofLp_local b)))

private lemma lintegral_gaussian_shift_indicator {K : ℕ} {α : Type*} [MeasurableSpace α]
    {s : Set (α × EuclideanSpace ℝ (Fin K))} (hs : MeasurableSet s)
    {g : ℝ → α} (hg : Measurable g) (θ : EuclideanSpace ℝ (Fin K)) (m : ℝ) :
    (gaussianReal 0 1) {η : ℝ | (g (m + η), θ) ∈ s} =
      ∫⁻ r : ℝ,
        s.indicator 1 (g r, θ) *
          ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(r - m) ^ 2 / 2)) ∂volume := by
  have hset : MeasurableSet {η : ℝ | (g (m + η), θ) ∈ s} :=
    hs.preimage ((hg.comp (measurable_const.add measurable_id)).prodMk measurable_const)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hset,
    ← lintegral_indicator hset]
  let shift : ℝ → ℝ := fun η ↦ m + η
  have hshift_mp : MeasurePreserving shift volume volume := measurePreserving_add_left volume m
  have hmeas_r : Measurable (fun r : ℝ ↦
      s.indicator 1 (g r, θ) *
        ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(r - m) ^ 2 / 2))) :=
    ((measurable_const.indicator
      (hs.preimage (hg.prodMk measurable_const))).mul
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (((measurable_id.sub measurable_const).pow_const 2).neg.div_const 2)))))
  rw [← hshift_mp.lintegral_comp hmeas_r]
  refine lintegral_congr fun η ↦ ?_
  by_cases hmem : (g (m + η), θ) ∈ s
  · have hmem' : η ∈ {η : ℝ | (g (m + η), θ) ∈ s} := hmem
    simp [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, gaussianPDF_def,
      gaussianPDFReal_def, shift]
  · have hmem' : η ∉ {η : ℝ | (g (m + η), θ) ∈ s} := hmem
    simp [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, shift]

private lemma measurable_itsHistoryWeight_right {K N k : ℕ} (β lam : ℝ)
    (h : ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) :
    Measurable (itsHistoryWeight (K := K) (N := N) (k := k) β lam h) := by
  have heq : itsHistoryWeight (K := K) (N := N) (k := k) β lam h =
      Function.uncurry (@itsHistoryWeight K N k β lam) ∘ Prod.mk h := by
    ext θ; rfl
  rw [heq]
  exact (measurable_itsHistoryWeight (K := K) (N := N) (k := k) β lam).comp
    measurable_prodMk_left

private lemma measurable_itsHistoryWeight_zero {K N : ℕ} (β lam : ℝ) :
    Measurable (fun q : ((Fin N → Fin K) × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin K) ↦
      itsHistoryWeight (K := K) (N := N) (k := 0) β lam (q.1, Fin.elim0) q.2) := by
  have heq : (fun q : ((Fin N → Fin K) × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin K) ↦
        itsHistoryWeight (K := K) (N := N) (k := 0) β lam (q.1, Fin.elim0) q.2) =
      Function.uncurry (@itsHistoryWeight K N 0 β lam) ∘ fun q ↦ ((q.1, Fin.elim0), q.2) := by
    ext ⟨d, θ⟩; rfl
  rw [heq]
  exact (measurable_itsHistoryWeight (K := K) (N := N) (k := 0) β lam).comp
    ((measurable_fst.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → Fin K × ℝ)))).prodMk
      measurable_snd)

end MeasurabilityHelpers

section BaseCaseDisintegration

private lemma lintegral_demo_cond_event {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSDisintegrationData K N T β lam P) (dA : Fin N → Fin K)
    {E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))} (hE : MeasurableSet E) :
    ∫⁻ ω, {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
      (fun ω' ↦ E.indicator 1 (M.θ ω', M.ϑ ω')) ω ∂P =
      ∫⁻ p, E.indicator 1 p *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))
        ∂(P.map (fun ω ↦ (M.θ ω, M.ϑ ω))) := by
  let _ : Nonempty (Fin K) := ⟨⟨0, M.hK⟩⟩
  have hmeas_evt : MeasurableSet
      {ω | (M.θ ω, M.ϑ ω) ∈ E ∧ ∀ n : Fin N, M.demoActions n ω = dA n} := by
    have heq : {ω | (M.θ ω, M.ϑ ω) ∈ E ∧ ∀ n : Fin N, M.demoActions n ω = dA n} =
        ((fun ω ↦ (M.θ ω, M.ϑ ω)) ⁻¹' E) ∩
          ⋂ n : Fin N, (M.demoActions n) ⁻¹' {dA n} := by ext ω; simp
    rw [heq]
    exact ((M.hθ_meas.prodMk M.hϑ_meas) hE).inter
      (MeasurableSet.iInter fun n ↦ (M.hdemo_meas n) (measurableSet_singleton (dA n)))
  have hrew_ind : (fun ω ↦ {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
      (fun ω' ↦ E.indicator
        (1 : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) → ℝ≥0∞)
        (M.θ ω', M.ϑ ω')) ω) =
      {ω | (M.θ ω, M.ϑ ω) ∈ E ∧ ∀ n : Fin N, M.demoActions n ω = dA n}.indicator 1 := by
    ext ω
    by_cases h1 : (M.θ ω, M.ϑ ω) ∈ E <;> by_cases h2 : ∀ n : Fin N, M.demoActions n ω = dA n <;>
      simp [h1, h2]
  rw [hrew_ind, lintegral_indicator_one hmeas_evt, ← ofReal_measureReal,
    M.hdemo_cond E hE dA]
  have hnn : ∀ ω, 0 ≤ ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (M.ϑ ω) (dA n) :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ softmaxExpertProb_nonneg _ _ _ _
  have hint : Integrable
      (fun ω ↦ ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (M.ϑ ω) (dA n)) P := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    · refine (Finset.measurable_prod Finset.univ fun n _ ↦ ?_).aestronglyMeasurable
      simp_rw [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_euc_ofLp_local (dA n)).comp M.hϑ_meas))).div
        (Finset.measurable_sum Finset.univ fun b _ ↦
          Real.continuous_exp.measurable.comp
            (measurable_const.mul ((measurable_euc_ofLp_local b).comp M.hϑ_meas)))
    · rw [Real.norm_of_nonneg (hnn ω)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ softmaxExpertProb_nonneg _ _ _ _)
        (fun _ _ ↦ softmaxExpertProb_le_one _ _ _ _)
  have hprod_meas : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
      E.indicator (1 : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) → ℝ≥0∞) p *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))) :=
    (measurable_const.indicator hE).mul ((measurable_softmax_prod_euc β dA).comp measurable_snd)
  rw [ofReal_integral_eq_lintegral_ofReal hint.restrict (Filter.Eventually.of_forall hnn),
    ← lintegral_indicator ((M.hθ_meas.prodMk M.hϑ_meas) hE),
    lintegral_map hprod_meas (M.hθ_meas.prodMk M.hϑ_meas)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hmem : (M.θ ω, M.ϑ ω) ∈ E <;> simp [hmem]

private lemma lintegral_demo_cond_measurable {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSDisintegrationData K N T β lam P) (dA : Fin N → Fin K)
    {g : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
      (fun ω' ↦ g (M.θ ω', M.ϑ ω')) ω ∂P =
      ∫⁻ p, g p *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))
        ∂(P.map (fun ω ↦ (M.θ ω, M.ϑ ω))) := by
  have hmeas_evt : MeasurableSet {ω | ∀ n : Fin N, M.demoActions n ω = dA n} := by
    have heq : {ω | ∀ n : Fin N, M.demoActions n ω = dA n} =
        ⋂ n : Fin N, (M.demoActions n) ⁻¹' {dA n} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ (M.hdemo_meas n) (measurableSet_singleton (dA n))
  have hsoft_meas : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))) :=
    (measurable_softmax_prod_euc β dA).comp measurable_snd
  have hsimple : ∀ (s : SimpleFunc (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ℝ≥0∞),
      ∫⁻ ω, {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
        (fun ω' ↦ s (M.θ ω', M.ϑ ω')) ω ∂P =
        ∫⁻ p, s p *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))
          ∂(P.map (fun ω ↦ (M.θ ω, M.ϑ ω))) := by
    intro s
    have hdecomp : ∀ p, s p = ∑ c ∈ s.range, c * (s ⁻¹' {c}).indicator 1 p := fun p ↦ by
      rw [Finset.sum_eq_single (s p)]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hp; exact False.elim (hp (s.mem_range_self p))
    have hlhs_rew : ∀ ω, {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
          (fun ω' ↦ s (M.θ ω', M.ϑ ω')) ω =
        ∑ c ∈ s.range, c * {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
          (fun ω' ↦ (s ⁻¹' {c}).indicator 1 (M.θ ω', M.ϑ ω')) ω := fun ω ↦ by
      by_cases hω : ∀ n : Fin N, M.demoActions n ω = dA n <;> simp [hω, hdecomp]
    have hrhs_rew : ∀ p, s p *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n)) =
        ∑ c ∈ s.range, c * ((s ⁻¹' {c}).indicator 1 p *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))) :=
      fun p ↦ by
        rw [hdecomp p, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmeas_ind_lhs : ∀ c : ℝ≥0∞, Measurable (fun ω ↦
        {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
          (fun ω' ↦ (s ⁻¹' {c}).indicator
            (1 : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) → ℝ≥0∞)
            (M.θ ω', M.ϑ ω')) ω) := fun c ↦
      ((measurable_const.indicator (s.measurableSet_fiber c)).comp
        (M.hθ_meas.prodMk M.hϑ_meas)).indicator hmeas_evt
    have hmeas_ind_rhs : ∀ c : ℝ≥0∞, Measurable (fun p :
        EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        (s ⁻¹' {c}).indicator
          (1 : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) → ℝ≥0∞) p *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))) :=
      fun c ↦ (measurable_const.indicator (s.measurableSet_fiber c)).mul hsoft_meas
    simp_rw [hlhs_rew, hrhs_rew]
    rw [lintegral_finset_sum_local P s.range fun c _ ↦ (hmeas_ind_lhs c).const_mul c,
      lintegral_finset_sum_local _ s.range fun c _ ↦ (hmeas_ind_rhs c).const_mul c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lintegral_const_mul _ (hmeas_ind_lhs c),
      lintegral_const_mul _ (hmeas_ind_rhs c),
      lintegral_demo_cond_event M dA (s.measurableSet_fiber c)]
  have hsup_lhs : ∀ ω, {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
        (fun ω' ↦ g (M.θ ω', M.ϑ ω')) ω =
      ⨆ n : ℕ, {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
        (fun ω' ↦ (SimpleFunc.eapprox g n) (M.θ ω', M.ϑ ω')) ω := fun ω ↦ by
    by_cases hω : ∀ n : Fin N, M.demoActions n ω = dA n
    · simp [hω, SimpleFunc.iSup_eapprox_apply hg]
    · simp [hω]
  have hsup_rhs : ∀ p, g p *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n)) =
      ⨆ n : ℕ, (SimpleFunc.eapprox g n) p *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n)) := fun p ↦ by
    rw [← SimpleFunc.iSup_eapprox_apply hg p, ENNReal.iSup_mul]
  have hmeas_lhs_n : ∀ n : ℕ, Measurable (fun ω ↦
      {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
        (fun ω' ↦ (SimpleFunc.eapprox g n) (M.θ ω', M.ϑ ω')) ω) := fun n ↦
    ((SimpleFunc.eapprox g n).measurable.comp (M.hθ_meas.prodMk M.hϑ_meas)).indicator hmeas_evt
  have hmeas_rhs_n : ∀ n : ℕ, Measurable (fun p :
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
      (SimpleFunc.eapprox g n) p *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))) := fun n ↦
    (SimpleFunc.eapprox g n).measurable.mul hsoft_meas
  simp_rw [hsup_lhs, hsup_rhs]
  rw [lintegral_iSup hmeas_lhs_n
      (fun i j hij ω ↦ by
        by_cases hω : ∀ n : Fin N, M.demoActions n ω = dA n
        · simp [hω, SimpleFunc.monotone_eapprox g hij _]
        · simp [hω]),
    lintegral_iSup hmeas_rhs_n
      (fun i j hij p ↦ by gcongr; exact SimpleFunc.monotone_eapprox g hij p)]
  exact iSup_congr fun n ↦ hsimple (SimpleFunc.eapprox g n)

private lemma demo_theta_step {K N : ℕ} (β lam : ℝ)
    {s : Set (((Fin N → Fin K) × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin K))}
    (hs : MeasurableSet s) (dA : Fin N → Fin K) (θ : EuclideanSpace ℝ (Fin K)) :
    let c₀ : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * (√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K)
    let cN : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ N)
    let F0 : ℝ≥0∞ := ∫⁻ dR : Fin N → ℝ,
      s.indicator 1 ((dA, dR), θ) * cN *
        ENNReal.ofReal (∏ n : Fin N, Real.exp (-(dR n - θ.ofLp (dA n)) ^ 2 / 2)) ∂volume
    (∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
      c₀ * ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
        (F0 * ENNReal.ofReal
          (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n))) ∂volume) =
    ∫⁻ dR : Fin N → ℝ, (c₀ * cN) *
      ((Prod.mk (dA, dR) ⁻¹' s).indicator
        (itsHistoryWeight (K := K) (N := N) (k := 0) β lam ((dA, dR), Fin.elim0)) θ)
      ∂volume := by
  intro c₀ cN F0
  have hker_ϑ : Measurable (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).div_const
          2).measurable)
  have hker_soft : Measurable (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n))) :=
    hker_ϑ.mul (measurable_softmax_prod_euc β dA)
  have hrew_ϑ : ∀ ϑ : EuclideanSpace ℝ (Fin K),
        c₀ * ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          (F0 * ENNReal.ofReal
            (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n))) =
      (c₀ * ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * F0) *
        (ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          ENNReal.ofReal
            (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n))) := fun ϑ ↦ by
    ring
  simp_rw [hrew_ϑ]
  rw [lintegral_const_mul _ hker_soft]
  have hcomm :
      c₀ * ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * F0 *
        (∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
            ENNReal.ofReal
              (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n)) ∂volume) =
      (c₀ * ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
        ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
            ENNReal.ofReal
              (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n)) ∂volume) *
        F0 := by ring
  rw [hcomm]
  have hF0_meas : Measurable (fun dR : Fin N → ℝ ↦
      s.indicator 1 ((dA, dR), θ) * cN *
        ENNReal.ofReal (∏ n : Fin N, Real.exp (-(dR n - θ.ofLp (dA n)) ^ 2 / 2))) := by
    refine ((measurable_const.indicator
      (hs.preimage ((measurable_const.prodMk measurable_id).prodMk measurable_const))).mul
      measurable_const).mul ?_
    exact ENNReal.continuous_ofReal.measurable.comp
      (Finset.measurable_prod Finset.univ fun n _ ↦ Real.continuous_exp.measurable.comp
        (((measurable_pi_apply n).sub measurable_const).pow_const 2 |>.neg.div_const 2))
  dsimp only [F0]
  rw [← lintegral_const_mul _ hF0_meas]
  refine lintegral_congr fun dR ↦ ?_
  by_cases hmem : ((dA, dR), θ) ∈ s
  · have hmem' : θ ∈ Prod.mk (dA, dR) ⁻¹' s := hmem
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', Pi.one_apply,
      itsHistoryWeight_def, itsPosteriorLikelihoodFactor_def]
    have hfin0 : (∏ τ : Fin 0,
        Real.exp (-(((Fin.elim0 : Fin 0 → Fin K × ℝ) τ).2 -
          θ.ofLp ((Fin.elim0 : Fin 0 → Fin K × ℝ) τ).1) ^ 2 / 2)) = 1 := by simp
    rw [hfin0, ENNReal.ofReal_one, mul_one]; ring
  · have hmem' : θ ∉ Prod.mk (dA, dR) ⁻¹' s := hmem
    simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

private lemma map_demo_theta_density {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSDisintegrationData K N T β lam P)
    (s : Set (((Fin N → Fin K) × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin K)))
    (hs : MeasurableSet s) :
    let c₀ : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * (√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K)
    let cN : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ N)
    P.map (fun ω ↦ ((fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω), M.θ ω)) s =
      ∫⁻ d : (Fin N → Fin K) × (Fin N → ℝ), (c₀ * cN) *
        ∫⁻ θ : EuclideanSpace ℝ (Fin K), (Prod.mk d ⁻¹' s).indicator
          (itsHistoryWeight (K := K) (N := N) (k := 0) β lam (d, Fin.elim0)) θ ∂volume
        ∂(Measure.count.prod (volume : Measure (Fin N → ℝ))) := by
  intro c₀ cN
  have hjoint_noise :
      P.map (fun ω ↦ ((M.θ ω, M.ϑ ω, fun n ↦ M.demoActions n ω),
        fun n ↦ M.demoRewards n ω - (M.θ ω).ofLp (M.demoActions n ω))) =
      (P.map (fun ω ↦ (M.θ ω, M.ϑ ω, fun n ↦ M.demoActions n ω))).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
    have hm1 : Measurable (fun ω ↦ (M.θ ω, M.ϑ ω, fun n ↦ M.demoActions n ω)) :=
      M.hθ_meas.prodMk (M.hϑ_meas.prodMk (Measurable.of_eval M.hdemo_meas))
    have hm2 : Measurable (fun ω n ↦ M.demoRewards n ω - (M.θ ω).ofLp (M.demoActions n ω)) :=
      Measurable.of_eval fun n ↦
        (M.hdemo_rew_meas n).sub (measurable_euc_apply_action M.hθ_meas (M.hdemo_meas n))
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp
      M.hdemo_noise_indep, M.hdemo_noise_law.map_eq]
  have hpi_gauss : Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1) =
      (volume : Measure (Fin N → ℝ)).withDensity
        (fun e ↦ cN * ENNReal.ofReal (∏ n : Fin N, Real.exp (-(e n) ^ 2 / 2))) := by
    have hrew : (fun _ : Fin N ↦ gaussianReal 0 1) =
        fun _ : Fin N ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 1) := by
      ext1 _; rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    let instSF : ∀ i : Fin N, SigmaFinite
        ((fun _ : Fin N ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 1)) i) :=
      fun _ ↦ SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.coe_ne_top)
    rw [hrew, @pi_withDensity_eq (Fin N) _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _
      (fun _ ↦ gaussianPDF 0 1) (fun _ ↦ measurable_gaussianPDF 0 1) instSF]
    congr 1; ext e
    simp only [gaussianPDF_def, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, cN]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (by positivity)]
  let ψ : (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K)) ×
      (Fin N → ℝ) → ((Fin N → Fin K) × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin K) :=
    fun q ↦ ((q.1.2.2, fun n ↦ q.1.1.ofLp (q.1.2.2 n) + q.2 n), q.1.1)
  have hψ_meas : Measurable ψ := by
    refine (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
      (Measurable.of_eval fun n ↦ ?_)).prodMk (measurable_fst.comp measurable_fst)
    exact (measurable_euc_apply_action (measurable_fst.comp measurable_fst)
      ((measurable_pi_apply n).comp ((measurable_snd.comp measurable_snd).comp measurable_fst))).add
      ((measurable_pi_apply n).comp measurable_snd)
  have hcomp : (fun ω ↦ ((fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω), M.θ ω)) = ψ ∘
      (fun ω ↦ ((M.θ ω, M.ϑ ω, fun n ↦ M.demoActions n ω),
        fun n ↦ M.demoRewards n ω - (M.θ ω).ofLp (M.demoActions n ω))) := by
    ext ω : 1
    simp [ψ]
  have hm_all : Measurable (fun ω ↦ ((M.θ ω, M.ϑ ω, fun n ↦ M.demoActions n ω),
      fun n ↦ M.demoRewards n ω - (M.θ ω).ofLp (M.demoActions n ω))) :=
    (M.hθ_meas.prodMk (M.hϑ_meas.prodMk (Measurable.of_eval M.hdemo_meas))).prodMk
      (Measurable.of_eval fun n ↦
        (M.hdemo_rew_meas n).sub (measurable_euc_apply_action M.hθ_meas (M.hdemo_meas n)))
  rw [hcomp, ← Measure.map_map hψ_meas hm_all, hjoint_noise, Measure.map_apply hψ_meas hs,
    Measure.prod_apply (hs.preimage hψ_meas), hpi_gauss]
  have hinner_rew : ∀ q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K),
      ((volume : Measure (Fin N → ℝ)).withDensity
        (fun e ↦ cN * ENNReal.ofReal (∏ n : Fin N, Real.exp (-(e n) ^ 2 / 2))))
        (Prod.mk q ⁻¹' (ψ ⁻¹' s)) =
      ∫⁻ dR : Fin N → ℝ,
        s.indicator 1 ((q.2.2, dR), q.1) * cN *
          ENNReal.ofReal (∏ n : Fin N, Real.exp (-(dR n - q.1.ofLp (q.2.2 n)) ^ 2 / 2))
        ∂volume := fun q ↦ by
    rw [withDensity_apply _ (measurable_prodMk_left (hs.preimage hψ_meas)),
      ← lintegral_indicator (measurable_prodMk_left (hs.preimage hψ_meas))]
    let shift : (Fin N → ℝ) → (Fin N → ℝ) := fun e n ↦ q.1.ofLp (q.2.2 n) + e n
    have hshift_mp : MeasurePreserving shift (volume : Measure (Fin N → ℝ)) volume :=
      measurePreserving_add_left (volume : Measure (Fin N → ℝ)) (fun n ↦ q.1.ofLp (q.2.2 n))
    have hmeas_int : Measurable (fun dR : Fin N → ℝ ↦
        s.indicator 1 ((q.2.2, dR), q.1) * cN *
          ENNReal.ofReal (∏ n : Fin N, Real.exp (-(dR n - q.1.ofLp (q.2.2 n)) ^ 2 / 2))) := by
      refine ((measurable_const.indicator
        (hs.preimage ((measurable_const.prodMk measurable_id).prodMk measurable_const))).mul
        measurable_const).mul (ENNReal.continuous_ofReal.measurable.comp
          (Finset.measurable_prod Finset.univ fun n _ ↦ Real.continuous_exp.measurable.comp
            (((measurable_pi_apply n).sub measurable_const).pow_const 2 |>.neg.div_const 2)))
    rw [← hshift_mp.lintegral_comp hmeas_int]
    refine lintegral_congr fun e ↦ ?_
    by_cases hmem : ((q.2.2, shift e), q.1) ∈ s
    · have hmem' : e ∈ Prod.mk q ⁻¹' (ψ ⁻¹' s) := hmem
      simp [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, shift, mul_comm cN]
    · have hmem' : e ∉ Prod.mk q ⁻¹' (ψ ⁻¹' s) := hmem
      simp [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, shift]
  simp_rw [hinner_rew]
  let F0 : EuclideanSpace ℝ (Fin K) → (Fin N → Fin K) → ℝ≥0∞ :=
    fun θ dA ↦ ∫⁻ dR : Fin N → ℝ,
      s.indicator 1 ((dA, dR), θ) * cN *
        ENNReal.ofReal (∏ n : Fin N, Real.exp (-(dR n - θ.ofLp (dA n)) ^ 2 / 2)) ∂volume
  let F : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K) → ℝ≥0∞ :=
    fun q ↦ F0 q.1 q.2.2
  have hF_joint : Measurable (fun z :
      (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K)) ×
      (Fin N → ℝ) ↦
      s.indicator (1 : (((Fin N → Fin K) × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin K)) → ℝ≥0∞)
        ((z.1.2.2, z.2), z.1.1) * cN *
        ENNReal.ofReal (∏ n : Fin N, Real.exp (-(z.2 n - z.1.1.ofLp (z.1.2.2 n)) ^ 2 / 2))) := by
    have hact : Measurable (fun z :
        (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K)) ×
        (Fin N → ℝ) ↦ z.1.2.2) := (measurable_snd.comp measurable_snd).comp measurable_fst
    have hth : Measurable (fun z :
        (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K)) ×
        (Fin N → ℝ) ↦ z.1.1) := measurable_fst.comp measurable_fst
    refine ((measurable_const.indicator
      (hs.preimage ((hact.prodMk measurable_snd).prodMk hth))).mul measurable_const).mul ?_
    refine ENNReal.continuous_ofReal.measurable.comp
      (Finset.measurable_prod Finset.univ fun n _ ↦ ?_)
    have hdiff : Measurable (fun z :
        (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K)) ×
        (Fin N → ℝ) ↦ z.2 n - z.1.1.ofLp (z.1.2.2 n)) :=
      ((measurable_pi_apply n).comp measurable_snd).sub
        (measurable_euc_apply_action hth ((measurable_pi_apply n).comp hact))
    exact Real.continuous_exp.measurable.comp (((hdiff.pow_const 2).neg).div_const 2)
  have hF_meas : Measurable F := hF_joint.lintegral_prod_right'
  rw [lintegral_map hF_meas
    (M.hθ_meas.prodMk (M.hϑ_meas.prodMk (Measurable.of_eval M.hdemo_meas)))]
  have hsplit_F : ∀ ω, F (M.θ ω, M.ϑ ω, fun n ↦ M.demoActions n ω) =
      ∑ dA : Fin N → Fin K,
        {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
          (fun ω' ↦ F (M.θ ω', M.ϑ ω', dA)) ω := fun ω ↦ by
    rw [Finset.sum_eq_single (fun n ↦ M.demoActions n ω)]
    · simp
    · intro dA _ hdA
      have hnot : ¬ ∀ n : Fin N, M.demoActions n ω = dA n := fun h ↦
        hdA (funext fun n ↦ (h n).symm)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hmeas_term_dA : ∀ dA : Fin N → Fin K, Measurable (fun ω ↦
      {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
        (fun ω' ↦ F (M.θ ω', M.ϑ ω', dA)) ω) := fun dA ↦ by
    have hmeas_evt : MeasurableSet {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n} := by
      have heq : {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n} =
          ⋂ n : Fin N, (M.demoActions n) ⁻¹' {dA n} := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun n ↦ (M.hdemo_meas n) (measurableSet_singleton (dA n))
    exact (hF_meas.comp (M.hθ_meas.prodMk (M.hϑ_meas.prodMk measurable_const))).indicator
      hmeas_evt
  simp_rw [hsplit_F]
  rw [lintegral_finset_sum_local P Finset.univ fun dA _ ↦ hmeas_term_dA dA]
  have hterm_dA : ∀ dA : Fin N → Fin K,
      (∫⁻ ω, {ω' | ∀ n : Fin N, M.demoActions n ω' = dA n}.indicator
        (fun ω' ↦ F (M.θ ω', M.ϑ ω', dA)) ω ∂P) =
      ∫⁻ dR : Fin N → ℝ, (c₀ * cN) *
        ∫⁻ θ : EuclideanSpace ℝ (Fin K), (Prod.mk (dA, dR) ⁻¹' s).indicator
          (itsHistoryWeight (K := K) (N := N) (k := 0) β lam ((dA, dR), Fin.elim0)) θ
        ∂volume ∂volume := fun dA ↦ by
    have hFdA_meas : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        F (p.1, p.2, dA)) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    rw [lintegral_demo_cond_measurable M dA hFdA_meas,
      map_theta_vartheta_eq_withDensity_of_laws M.hlam M.θ M.ϑ M.hθ_meas M.hϑ_meas M.hθ_law
        M.hθ_indep M.hϑ_diff_indep M.hϑ_diff_law M.hϑ_diff_iIndep]
    have hdens_meas : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) := by
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
          ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp
            ((((continuous_norm.pow 2).neg).div_const 2).measurable.comp measurable_fst))
      have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp
            ((continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2)).div_const
              2).measurable)
      exact (measurable_const.mul h1).mul h2
    have hsoft_meas : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))) :=
      (measurable_softmax_prod_euc β dA).comp measurable_snd
    have hprod_f : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        F (p.1, p.2, dA) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))) :=
      hFdA_meas.mul hsoft_meas
    change ∫⁻ p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K),
        F (p.1, p.2, dA) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (dA n))
        ∂((volume.prod volume).withDensity fun p ↦
          c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
            ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hprod_f,
      lintegral_prod _ (hdens_meas.mul hprod_f).aemeasurable]
    dsimp only [Pi.mul_apply]
    simp_rw [show ∀ θ ϑ : EuclideanSpace ℝ (Fin K),
        F (θ, ϑ, dA) = F0 θ dA from fun _ _ ↦ rfl]
    rw [lintegral_congr fun θ ↦ demo_theta_step β lam hs dA θ]
    have hswap_meas : Measurable (fun q : EuclideanSpace ℝ (Fin K) × (Fin N → ℝ) ↦
        (c₀ * cN) * (Prod.mk (dA, q.2) ⁻¹' s).indicator
          (itsHistoryWeight (K := K) (N := N) (k := 0) β lam ((dA, q.2), Fin.elim0)) q.1) := by
      refine measurable_const.mul ?_
      have hrew_ind : (fun q : EuclideanSpace ℝ (Fin K) × (Fin N → ℝ) ↦
            (Prod.mk (dA, q.2) ⁻¹' s).indicator
              (itsHistoryWeight (K := K) (N := N) (k := 0) β lam ((dA, q.2), Fin.elim0)) q.1) =
          {q : EuclideanSpace ℝ (Fin K) × (Fin N → ℝ) | ((dA, q.2), q.1) ∈ s}.indicator
            (fun q ↦ itsHistoryWeight (K := K) (N := N) (k := 0) β lam
              ((dA, q.2), Fin.elim0) q.1) := by
        ext ⟨θ, dR⟩; by_cases hmem : ((dA, dR), θ) ∈ s <;> simp [hmem]
      have hrew_w : (fun q : EuclideanSpace ℝ (Fin K) × (Fin N → ℝ) ↦
            itsHistoryWeight (K := K) (N := N) (k := 0) β lam ((dA, q.2), Fin.elim0) q.1) =
          (fun q : ((Fin N → Fin K) × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin K) ↦
            itsHistoryWeight (K := K) (N := N) (k := 0) β lam (q.1, Fin.elim0) q.2) ∘
            (fun q : EuclideanSpace ℝ (Fin K) × (Fin N → ℝ) ↦ ((dA, q.2), q.1)) := rfl
      rw [hrew_ind, hrew_w]
      exact Measurable.indicator
        ((measurable_itsHistoryWeight_zero β lam).comp
          (((measurable_const (a := dA)).prodMk measurable_snd).prodMk measurable_fst))
        (hs.preimage (((measurable_const (a := dA)).prodMk measurable_snd).prodMk measurable_fst))
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    refine lintegral_congr fun dR ↦ ?_
    exact lintegral_const_mul _
      ((measurable_itsHistoryWeight_right β lam ((dA, dR), Fin.elim0)).indicator
        (measurable_prodMk_left hs))
  simp_rw [hterm_dA]
  have houter_meas : Measurable (fun d : (Fin N → Fin K) × (Fin N → ℝ) ↦
      (c₀ * cN) * ∫⁻ θ : EuclideanSpace ℝ (Fin K), (Prod.mk d ⁻¹' s).indicator
        (itsHistoryWeight (K := K) (N := N) (k := 0) β lam (d, Fin.elim0)) θ ∂volume) := by
    refine measurable_const.mul ?_
    have heq : (fun d : (Fin N → Fin K) × (Fin N → ℝ) ↦
          ∫⁻ θ : EuclideanSpace ℝ (Fin K), (Prod.mk d ⁻¹' s).indicator
            (itsHistoryWeight (K := K) (N := N) (k := 0) β lam (d, Fin.elim0)) θ ∂volume) =
        fun d ↦ ∫⁻ θ : EuclideanSpace ℝ (Fin K),
          s.indicator (fun q ↦ itsHistoryWeight (K := K) (N := N) (k := 0) β lam
            (q.1, Fin.elim0) q.2) (d, θ) ∂volume := by
      ext d; refine lintegral_congr fun θ ↦ ?_
      by_cases hmem : (d, θ) ∈ s <;> simp [hmem]
    rw [heq]
    exact ((measurable_itsHistoryWeight_zero β lam).indicator hs).lintegral_prod_right'
  rw [lintegral_prod _ houter_meas.aemeasurable, lintegral_count, tsum_fintype]

/-- Base-case ($k = 0$) Bayes posterior disintegration on `InformedTSDisintegrationData`. -/
theorem condDistrib_theta_history_zero_of_data {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSDisintegrationData K N T β lam P) :
    condDistrib M.θ (M.history 0 (Nat.zero_le T)) P =ᵐ[P.map (M.history 0 (Nat.zero_le T))]
      itsPosteriorKernel β lam := by
  let _ : Nonempty (Fin K) := ⟨⟨0, M.hK⟩⟩
  have : IsMarkovKernel (itsPosteriorKernel (K := K) (N := N) (k := 0) β lam) :=
    isMarkovKernel_itsPosteriorKernel β M.hlam
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * (√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K)
  let cN : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ N)
  let D₀ : Ω → (Fin N → Fin K) × (Fin N → ℝ) :=
    fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω)
  have hD₀_meas : Measurable D₀ :=
    (Measurable.of_eval M.hdemo_meas).prodMk (Measurable.of_eval M.hdemo_rew_meas)
  let κ₀ : Kernel ((Fin N → Fin K) × (Fin N → ℝ)) (EuclideanSpace ℝ (Fin K)) :=
    (itsPosteriorKernel (K := K) (N := N) (k := 0) β lam).comap
      (fun d ↦ (d, Fin.elim0)) (measurable_id.prodMk measurable_const)
  have hcomp_D₀ : P.map (fun ω ↦ (D₀ ω, M.θ ω)) = (P.map D₀) ⊗ₘ κ₀ := by
    have hfst_eq : (P.map (fun ω ↦ (D₀ ω, M.θ ω))).fst = P.map D₀ :=
      Measure.map_map measurable_fst (hD₀_meas.prodMk M.hθ_meas)
    have hw0_meas : Measurable (Function.uncurry
        (fun (d : (Fin N → Fin K) × (Fin N → ℝ)) (θ : EuclideanSpace ℝ (Fin K)) ↦
          itsHistoryWeight (K := K) (N := N) (k := 0) β lam (d, Fin.elim0) θ)) := by
      have heq : Function.uncurry
          (fun (d : (Fin N → Fin K) × (Fin N → ℝ)) (θ : EuclideanSpace ℝ (Fin K)) ↦
            itsHistoryWeight (K := K) (N := N) (k := 0) β lam (d, Fin.elim0) θ) =
          fun q ↦ itsHistoryWeight (K := K) (N := N) (k := 0) β lam (q.1, Fin.elim0) q.2 := by
        ext ⟨d, θ⟩; rfl
      rw [heq]
      exact measurable_itsHistoryWeight_zero β lam
    rw [← hfst_eq]
    exact compProd_eq_of_density_factor
      (Measure.count.prod (volume : Measure (Fin N → ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin K)))
      (fun _ ↦ c₀ * cN) measurable_const
      (fun d θ ↦ itsHistoryWeight (K := K) (N := N) (k := 0) β lam (d, Fin.elim0) θ)
      hw0_meas
      (fun d ↦ by
        simp only [itsHistoryWeight_def]
        exact (itsPosterior_norm_pos_ne_top β M.hlam d.1 d.2
          (fun s : Fin 0 ↦ ((Fin.elim0 : Fin 0 → Fin K × ℝ) s).1)
          (fun s : Fin 0 ↦ ((Fin.elim0 : Fin 0 → Fin K × ℝ) s).2)).1)
      (fun d ↦ by
        simp only [itsHistoryWeight_def]
        exact (itsPosterior_norm_pos_ne_top β M.hlam d.1 d.2
          (fun s : Fin 0 ↦ ((Fin.elim0 : Fin 0 → Fin K × ℝ) s).1)
          (fun s : Fin 0 ↦ ((Fin.elim0 : Fin 0 → Fin K × ℝ) s).2)).2)
      κ₀
      (fun d s hs ↦ by
        simp only [κ₀, Kernel.comap_apply, itsPosteriorKernel_apply, itsPosteriorMeasure_def,
          smul_apply, smul_eq_mul, withDensity_apply _ hs, itsHistoryWeight_def])
      inferInstance
      (P.map (fun ω ↦ (D₀ ω, M.θ ω)))
      (map_demo_theta_density M)
  let e₀ : ((Fin N → Fin K) × (Fin N → ℝ)) ≃ᵐ
      (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin 0 → Fin K × ℝ)) :=
    { toEquiv :=
        { toFun := fun d ↦ (d, Fin.elim0)
          invFun := Prod.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨d, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i) }
      measurable_toFun := measurable_id.prodMk measurable_const
      measurable_invFun := measurable_fst }
  have hH₀_eq : M.history 0 (Nat.zero_le T) = e₀ ∘ D₀ := by
    ext ω : 1
    simp only [InformedTSDisintegrationData.history_apply, Function.comp_apply, e₀, D₀,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    exact Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
  have hcomp_H₀ : P.map (fun ω ↦ (M.history 0 (Nat.zero_le T) ω, M.θ ω)) =
      (P.map (M.history 0 (Nat.zero_le T))) ⊗ₘ itsPosteriorKernel β lam := by
    have hmap_e : P.map (fun ω ↦ (M.history 0 (Nat.zero_le T) ω, M.θ ω)) =
        (P.map (fun ω ↦ (D₀ ω, M.θ ω))).map (Prod.map e₀ id) := by
      rw [Measure.map_map (e₀.measurable.prodMap measurable_id) (hD₀_meas.prodMk M.hθ_meas)]
      congr 1; ext ω : 1
      exact Prod.ext (congrFun hH₀_eq ω) rfl
    have hmap_fst : P.map (M.history 0 (Nat.zero_le T)) = (P.map D₀).map e₀ := by
      rw [hH₀_eq, Measure.map_map e₀.measurable hD₀_meas]
    rw [hmap_e, hcomp_D₀, hmap_fst]
    ext s hs
    rw [Measure.map_apply (e₀.measurable.prodMap measurable_id) hs,
      Measure.compProd_apply (hs.preimage (e₀.measurable.prodMap measurable_id)),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e₀.measurable]
    refine lintegral_congr fun d ↦ ?_
    have hpre : (Prod.mk d ⁻¹' ((Prod.map e₀ id) ⁻¹' s) : Set (EuclideanSpace ℝ (Fin K))) =
        Prod.mk (e₀ d) ⁻¹' s := by ext θ; simp
    rw [hpre]
    simp only [κ₀, Kernel.comap_apply, e₀, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  exact condDistrib_ae_eq_of_measure_eq_compProd
    (M.measurable_history 0 (Nat.zero_le T)).aemeasurable M.hθ_meas.aemeasurable hcomp_H₀

/-- Base-case ($k = 0$) Bayes posterior disintegration (`algorithm.tex`,
Eq. `eqn:posterior_update`): given the offline dataset $H_0 = (\mathcal{D}_0, \emptyset)$, the
conditional distribution of $\theta$ equals `itsPosteriorKernel β lam` almost everywhere. -/
theorem condDistrib_theta_history_zero {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSGaussianModel K N T β lam P) :
    condDistrib M.θ (M.history 0 (Nat.zero_le T)) P =ᵐ[P.map (M.history 0 (Nat.zero_le T))]
      itsPosteriorKernel β lam :=
  condDistrib_theta_history_zero_of_data M.toDisintegrationData

end BaseCaseDisintegration

section InductivePosteriorDisintegration

private lemma map_history_act_theta_eq_compProd {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSDisintegrationData K N T β lam P) (t : Fin T)
    (ih : condDistrib M.θ (M.history t.val (le_of_lt t.isLt)) P
      =ᵐ[P.map (M.history t.val (le_of_lt t.isLt))]
      itsPosteriorKernel (K := K) (N := N) (k := t.val) β lam) :
    P.map (fun ω ↦ ((M.history t.val (le_of_lt t.isLt) ω, M.act t ω), M.θ ω)) =
      (P.map (fun ω ↦ (M.history t.val (le_of_lt t.isLt) ω, M.act t ω))).compProd
        (Kernel.prodMkRight (Fin K) (itsPosteriorKernel (K := K) (N := N) (k := t.val) β lam)) := by
  have := M.hΩ_std
  let _ : Nonempty (Fin K) := ⟨⟨0, M.hK⟩⟩
  have : IsMarkovKernel (itsPosteriorKernel (K := K) (N := N) (k := t.val) β lam) :=
    isMarkovKernel_itsPosteriorKernel β M.hlam
  let Hk := M.history t.val (le_of_lt t.isLt)
  have hHk_meas : Measurable Hk := M.measurable_history t.val (le_of_lt t.isLt)
  have hci_θ : M.θ ⟂ᵢ[Hk, hHk_meas; P] M.act t := M.hact_cond_indep t
  have h1 := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    M.hθ_meas (M.hact_meas t) hHk_meas).mp hci_θ.symm
  have hqmp : QuasiMeasurePreserving Prod.fst
      (P.map (fun ω ↦ (Hk ω, M.act t ω))) (P.map Hk) := by
    have hfst : (P.map (fun ω ↦ (Hk ω, M.act t ω))).map Prod.fst = P.map Hk :=
      Measure.map_map measurable_fst (hHk_meas.prodMk (M.hact_meas t))
    exact ⟨measurable_fst.aemeasurable, hfst ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hcd_ha :
      condDistrib M.θ (fun ω ↦ (Hk ω, M.act t ω)) P =ᵐ[P.map (fun ω ↦ (Hk ω, M.act t ω))]
        Kernel.prodMkRight (Fin K) (itsPosteriorKernel (K := K) (N := N) (k := t.val) β lam) := by
    filter_upwards [h1, hqmp.ae ih] with ha ha1 ha2
    rw [ha1, Kernel.prodMkRight_apply, ha2, Kernel.prodMkRight_apply]
  rw [← compProd_map_condDistrib (hHk_meas.prodMk (M.hact_meas t)).aemeasurable
    M.hθ_meas.aemeasurable]
  exact Measure.compProd_congr hcd_ha

private def historyStepEquiv (K N k : ℕ) :
    ((((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × Fin K) × ℝ ≃ᵐ
      (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) where
  toEquiv :=
    { toFun := fun p ↦ (p.1.1.1, Fin.snoc p.1.1.2 (p.1.2, p.2))
      invFun := fun h' ↦ (((h'.1, Fin.init h'.2), (h'.2 (Fin.last k)).1),
        (h'.2 (Fin.last k)).2)
      left_inv := fun ⟨⟨⟨d, f⟩, a⟩, r⟩ ↦ by ext <;> simp [Fin.init_snoc]
      right_inv := fun ⟨d, g⟩ ↦ by ext <;> simp [Fin.snoc_init_self] }
  measurable_toFun := by
    refine (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (Measurable.of_eval fun j : Fin (k + 1) ↦ ?_)
    induction j using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using measurable_fst.snd.prodMk measurable_snd
    | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst))
  measurable_invFun := by
    refine ((measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦ ?_)).prodMk ?_).prodMk ?_
    · exact (measurable_pi_apply i.castSucc).comp measurable_snd
    · exact measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
    · exact measurable_snd.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)

private lemma succ_step_integrand_eq {K N k : ℕ} (β lam : ℝ)
    {s : Set ((((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ×
      EuclideanSpace ℝ (Fin K))}
    (ha : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × Fin K) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    (∫⁻ θ' : EuclideanSpace ℝ (Fin K),
      itsHistoryWeight (K := K) (N := N) (k := k) β lam ha.1 θ' ∂volume)⁻¹ *
      (itsHistoryWeight (K := K) (N := N) (k := k) β lam ha.1 θ *
        (s.indicator 1 (historyStepEquiv K N k (ha, r), θ) *
          ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(r - θ.ofLp ha.2) ^ 2 / 2)))) =
    ((∫⁻ θ' : EuclideanSpace ℝ (Fin K),
        itsHistoryWeight (K := K) (N := N) (k := k) β lam ha.1 θ' ∂volume)⁻¹ *
      ENNReal.ofReal (√(2 * π))⁻¹) *
      (Prod.mk (historyStepEquiv K N k (ha, r)) ⁻¹' s).indicator
        (itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam
          (historyStepEquiv K N k (ha, r))) θ := by
  by_cases hmem : (historyStepEquiv K N k (ha, r), θ) ∈ s
  · have hmem' : θ ∈ Prod.mk (historyStepEquiv K N k (ha, r)) ⁻¹' s := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    simp only [Pi.one_apply, itsHistoryWeight_def, itsPosteriorLikelihoodFactor_def,
      historyStepEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [ENNReal.ofReal_mul (by positivity)]
    have hprod_succ :
        (∏ τ : Fin (k + 1),
          Real.exp (-((Fin.snoc (α := fun _ ↦ Fin K × ℝ) ha.1.2 (ha.2, r) τ).2 -
            θ.ofLp (Fin.snoc (α := fun _ ↦ Fin K × ℝ) ha.1.2 (ha.2, r) τ).1) ^ 2 / 2)) =
        (∏ τ : Fin k, Real.exp (-((ha.1.2 τ).2 - θ.ofLp (ha.1.2 τ).1) ^ 2 / 2)) *
          Real.exp (-(r - θ.ofLp ha.2) ^ 2 / 2) := by
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hprod_succ, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
    ring
  · have hmem' : θ ∉ Prod.mk (historyStepEquiv K N k (ha, r)) ⁻¹' s := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    simp

private lemma lintegral_smul_withDensity_fubini {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] (c : ℝ≥0∞) {w : α → ℝ≥0∞} (hw : Measurable w)
    {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a, (∫⁻ b, g (a, b) ∂ν) ∂(c • μ.withDensity w) =
      ∫⁻ b, c * ∫⁻ a, w a * g (a, b) ∂μ ∂ν := by
  rw [lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul μ hw hg.lintegral_prod_right']
  dsimp only [Pi.mul_apply]
  have hpull : ∀ a, w a * ∫⁻ b, g (a, b) ∂ν = ∫⁻ b, w a * g (a, b) ∂ν :=
    fun a ↦ (lintegral_const_mul _ (hg.comp measurable_prodMk_left)).symm
  rw [show (∫⁻ a, w a * ∫⁻ b, g (a, b) ∂ν ∂μ) = ∫⁻ a, ∫⁻ b, w a * g (a, b) ∂ν ∂μ from
      lintegral_congr hpull]
  have hswap : Measurable (fun p : α × β ↦ w p.1 * g (p.1, p.2)) :=
    (hw.comp measurable_fst).mul hg
  have hswap' : Measurable (fun q : β × α ↦ w q.2 * g (q.2, q.1)) :=
    (hw.comp measurable_snd).mul (hg.comp (measurable_snd.prodMk measurable_fst))
  rw [lintegral_lintegral_swap hswap.aemeasurable, smul_eq_mul,
    ← lintegral_const_mul _ hswap'.lintegral_prod_right']

private lemma succ_step_slice_eval {K N k : ℕ} (β lam : ℝ)
    {s : Set ((((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ×
      EuclideanSpace ℝ (Fin K))} (hs : MeasurableSet s)
    (ha : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × Fin K) :
    let e_step := historyStepEquiv K N k
    let Φ :
        (((((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × Fin K) ×
          EuclideanSpace ℝ (Fin K)) × ℝ →
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ×
          EuclideanSpace ℝ (Fin K) :=
      fun q ↦ (e_step (q.1.1, q.1.2.ofLp q.1.1.2 + q.2), q.1.2)
    let Zk : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) → ℝ≥0∞ :=
      fun h ↦ ∫⁻ θ : EuclideanSpace ℝ (Fin K),
        itsHistoryWeight (K := K) (N := N) (k := k) β lam h θ ∂volume
    let c : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) → ℝ≥0∞ :=
      fun h' ↦ (Zk (h'.1, Fin.init h'.2))⁻¹ * ENNReal.ofReal (√(2 * π))⁻¹
    (∫⁻ θ : EuclideanSpace ℝ (Fin K),
      (gaussianReal 0 1) (Prod.mk (ha, θ) ⁻¹' (Φ ⁻¹' s))
      ∂((Kernel.prodMkRight (Fin K)
        (itsPosteriorKernel (K := K) (N := N) (k := k) β lam)) ha)) =
    ∫⁻ r : ℝ,
      c (e_step (ha, r)) *
        ∫⁻ θ : EuclideanSpace ℝ (Fin K),
          (Prod.mk (e_step (ha, r)) ⁻¹' s).indicator
            (itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam (e_step (ha, r))) θ
        ∂volume ∂volume := by
  intro e_step Φ Zk c
  have h_slice : ∀ θ : EuclideanSpace ℝ (Fin K),
      (gaussianReal 0 1) (Prod.mk (ha, θ) ⁻¹' (Φ ⁻¹' s)) =
        ∫⁻ r : ℝ,
          s.indicator 1 (e_step (ha, r), θ) *
            ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(r - θ.ofLp ha.2) ^ 2 / 2)) ∂volume :=
    fun θ ↦ lintegral_gaussian_shift_indicator hs
      (e_step.measurable.comp (measurable_const.prodMk measurable_id)) θ (θ.ofLp ha.2)
  have hZ_eq : (∫⁻ θ' : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-‖θ'‖ ^ 2 / 2)) *
          itsPosteriorLikelihoodFactor β lam ha.1.1.1 ha.1.1.2
            (fun s ↦ (ha.1.2 s).1) (fun s ↦ (ha.1.2 s).2) θ' ∂volume) =
      Zk ha.1 :=
    lintegral_congr fun θ' ↦ (itsHistoryWeight_def β lam ha.1 θ').symm
  have hw_eq : (fun θ : EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
          itsPosteriorLikelihoodFactor β lam ha.1.1.1 ha.1.1.2
            (fun s ↦ (ha.1.2 s).1) (fun s ↦ (ha.1.2 s).2) θ) =
      itsHistoryWeight (K := K) (N := N) (k := k) β lam ha.1 := by
    ext θ; exact (itsHistoryWeight_def β lam ha.1 θ).symm
  have hpost_eq : (Kernel.prodMkRight (Fin K)
        (itsPosteriorKernel (K := K) (N := N) (k := k) β lam)) ha =
      (Zk ha.1)⁻¹ • volume.withDensity
        (itsHistoryWeight (K := K) (N := N) (k := k) β lam ha.1) := by
    rw [Kernel.prodMkRight_apply, itsPosteriorKernel_apply, itsPosteriorMeasure_def, hZ_eq, hw_eq]
  have hw_meas : Measurable (itsHistoryWeight (K := K) (N := N) (k := k) β lam ha.1) :=
    measurable_itsHistoryWeight_right β lam ha.1
  have hg_joint : Measurable (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      s.indicator (1 : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ×
        EuclideanSpace ℝ (Fin K) → ℝ≥0∞) (e_step (ha, p.2), p.1) *
        ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(p.2 - p.1.ofLp ha.2) ^ 2 / 2))) := by
    refine (measurable_const.indicator
      (hs.preimage ((e_step.measurable.comp (measurable_const.prodMk measurable_snd)).prodMk
        measurable_fst))).mul ?_
    exact ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((((measurable_snd.sub ((measurable_euc_ofLp_local ha.2).comp measurable_fst)).pow_const
          2).neg).div_const 2)))
  rw [lintegral_congr fun θ ↦ h_slice θ, hpost_eq,
    lintegral_smul_withDensity_fubini volume volume (Zk ha.1)⁻¹ hw_meas hg_joint]
  refine lintegral_congr fun r ↦ ?_
  have hinner_r : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      s.indicator (1 : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ×
        EuclideanSpace ℝ (Fin K) → ℝ≥0∞) (e_step (ha, r), θ) *
        ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(r - θ.ofLp ha.2) ^ 2 / 2))) := by
    refine (measurable_const.indicator
      (hs.preimage (measurable_const.prodMk measurable_id))).mul ?_
    exact ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((((measurable_const.sub (measurable_euc_ofLp_local ha.2)).pow_const 2).neg).div_const
          2)))
  have hmul_r : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      itsHistoryWeight (K := K) (N := N) (k := k) β lam ha.1 θ *
        (s.indicator 1 (e_step (ha, r), θ) *
          ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(r - θ.ofLp ha.2) ^ 2 / 2)))) :=
    hw_meas.mul hinner_r
  have hinit : ((e_step (ha, r)).1, Fin.init (e_step (ha, r)).2) = ha.1 := by
    ext <;> simp [e_step, historyStepEquiv, Fin.init_snoc]
  have hZ_eq' : c (e_step (ha, r)) = (Zk ha.1)⁻¹ * ENNReal.ofReal (√(2 * π))⁻¹ := by
    dsimp only [c]; rw [hinit]
  rw [← lintegral_const_mul _ hmul_r, hZ_eq', ← lintegral_const_mul _
    ((measurable_itsHistoryWeight_right (K := K) (N := N) (k := k + 1) β lam
      (e_step (ha, r))).indicator (measurable_prodMk_left hs))]
  exact lintegral_congr fun θ ↦ succ_step_integrand_eq β lam ha r θ

private lemma condDistrib_theta_history_succ {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSDisintegrationData K N T β lam P) (k : ℕ) (hk1 : k + 1 ≤ T)
    (ih : condDistrib M.θ (M.history k (Nat.le_of_succ_le hk1)) P
      =ᵐ[P.map (M.history k (Nat.le_of_succ_le hk1))]
      itsPosteriorKernel (K := K) (N := N) (k := k) β lam) :
    condDistrib M.θ (M.history (k + 1) hk1) P =ᵐ[P.map (M.history (k + 1) hk1)]
      itsPosteriorKernel (K := K) (N := N) (k := k + 1) β lam := by
  have := M.hΩ_std
  let _ : Nonempty (Fin K) := ⟨⟨0, M.hK⟩⟩
  have : IsMarkovKernel (itsPosteriorKernel (K := K) (N := N) (k := k) β lam) :=
    isMarkovKernel_itsPosteriorKernel β M.hlam
  have : IsMarkovKernel (itsPosteriorKernel (K := K) (N := N) (k := k + 1) β lam) :=
    isMarkovKernel_itsPosteriorKernel β M.hlam
  let hk : k ≤ T := Nat.le_of_succ_le hk1
  let t : Fin T := ⟨k, Nat.lt_of_succ_le hk1⟩
  let Hk := M.history k hk
  let Hk1 := M.history (k + 1) hk1
  have hHk_meas : Measurable Hk := M.measurable_history k hk
  have hHk1_meas : Measurable Hk1 := M.measurable_history (k + 1) hk1
  have hjoint_ha_θ := map_history_act_theta_eq_compProd M t ih
  have hnoise_ind :
      IndepFun (fun ω ↦ ((Hk ω, M.act t ω), M.θ ω)) (M.onlineNoise t) P := by
    let proj :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) ×
          EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K →
        ((((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × Fin K) ×
          EuclideanSpace ℝ (Fin K) :=
      fun q ↦ ((q.1, q.2.2.2), q.2.1)
    have hproj : Measurable proj :=
      (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd)
    exact (M.honline_noise_indep t).comp hproj measurable_id
  have hjoint_all :
      P.map (fun ω ↦ (((Hk ω, M.act t ω), M.θ ω), M.onlineNoise t ω)) =
      (P.map (fun ω ↦ ((Hk ω, M.act t ω), M.θ ω))).prod (gaussianReal 0 1) := by
    have hm1 : Measurable (fun ω ↦ ((Hk ω, M.act t ω), M.θ ω)) :=
      (hHk_meas.prodMk (M.hact_meas t)).prodMk M.hθ_meas
    have hm2 : Measurable (M.onlineNoise t) :=
      (M.hrew_meas t).sub (measurable_euc_apply_action M.hθ_meas (M.hact_meas t))
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hnoise_ind,
      M.onlineNoise_def, (M.honline_noise_law t).map_eq]
  let e_step := historyStepEquiv K N k
  let Φ :
      (((((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × Fin K) ×
        EuclideanSpace ℝ (Fin K)) × ℝ →
      (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ×
        EuclideanSpace ℝ (Fin K) :=
    fun q ↦ (e_step (q.1.1, q.1.2.ofLp q.1.1.2 + q.2), q.1.2)
  have hΦ_meas : Measurable Φ :=
    (e_step.measurable.comp (measurable_fst.fst.prodMk
      ((measurable_euc_apply_action measurable_fst.snd measurable_fst.fst.snd).add
        measurable_snd))).prodMk measurable_fst.snd
  have hcomp_Hk1 : (fun ω ↦ (Hk1 ω, M.θ ω)) =
      Φ ∘ (fun ω ↦ (((Hk ω, M.act t ω), M.θ ω), M.onlineNoise t ω)) := by
    ext ω : 1
    refine Prod.ext ?_ rfl
    simp only [Φ, e_step, historyStepEquiv, Hk1, Hk, InformedTSDisintegrationData.history_apply,
      Function.comp_apply, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine Prod.ext rfl ?_
    funext j
    induction j using Fin.lastCases with
    | last =>
        simp [t, InformedTSDisintegrationData.onlineNoise_apply]
    | cast i =>
        simp [t]
  let Zk : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) → ℝ≥0∞ :=
    fun h ↦ ∫⁻ θ : EuclideanSpace ℝ (Fin K),
      itsHistoryWeight (K := K) (N := N) (k := k) β lam h θ ∂volume
  let ν : Measure (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) :=
    ((P.map (fun ω ↦ (Hk ω, M.act t ω))).prod (volume : Measure ℝ)).map e_step
  let c : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) → ℝ≥0∞ :=
    fun h' ↦ (Zk (h'.1, Fin.init h'.2))⁻¹ * ENNReal.ofReal (√(2 * π))⁻¹
  have hc_meas : Measurable c := by
    have hZk_meas : Measurable Zk :=
      (measurable_itsHistoryWeight (K := K) (N := N) (k := k) β lam).lintegral_prod_right'
    have hinit_meas : Measurable (fun h' :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ↦
        (h'.1, Fin.init h'.2)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    exact ((hZk_meas.comp hinit_meas).inv).mul measurable_const
  have hcomp_Hk1_prod : P.map (fun ω ↦ (Hk1 ω, M.θ ω)) =
      (P.map Hk1) ⊗ₘ itsPosteriorKernel (K := K) (N := N) (k := k + 1) β lam := by
    have hfst_eq : (P.map (fun ω ↦ (Hk1 ω, M.θ ω))).fst = P.map Hk1 :=
      Measure.map_map measurable_fst (hHk1_meas.prodMk M.hθ_meas)
    rw [← hfst_eq]
    refine compProd_eq_of_density_factor ν (volume : Measure (EuclideanSpace ℝ (Fin K)))
      c hc_meas (itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam)
      (measurable_itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam)
      (fun h' ↦ by
        simp only [itsHistoryWeight_def]
        exact (itsPosterior_norm_pos_ne_top β M.hlam h'.1.1 h'.1.2
          (fun s ↦ (h'.2 s).1) (fun s ↦ (h'.2 s).2)).1)
      (fun h' ↦ by
        simp only [itsHistoryWeight_def]
        exact (itsPosterior_norm_pos_ne_top β M.hlam h'.1.1 h'.1.2
          (fun s ↦ (h'.2 s).1) (fun s ↦ (h'.2 s).2)).2)
      (itsPosteriorKernel (K := K) (N := N) (k := k + 1) β lam)
      (fun h' s hs ↦ by
        simp only [itsPosteriorKernel_apply, itsPosteriorMeasure_def, smul_apply, smul_eq_mul,
          withDensity_apply _ hs, itsHistoryWeight_def])
      (isMarkovKernel_itsPosteriorKernel β M.hlam)
      (P.map (fun ω ↦ (Hk1 ω, M.θ ω))) ?_
    intro s hs
    have hm_all : Measurable (fun ω ↦ (((Hk ω, M.act t ω), M.θ ω), M.onlineNoise t ω)) :=
      ((hHk_meas.prodMk (M.hact_meas t)).prodMk M.hθ_meas).prodMk
        ((M.hrew_meas t).sub (measurable_euc_apply_action M.hθ_meas (M.hact_meas t)))
    rw [hcomp_Hk1, ← Measure.map_map hΦ_meas hm_all, hjoint_all, hjoint_ha_θ,
      Measure.map_apply hΦ_meas hs, Measure.prod_apply (hs.preimage hΦ_meas),
      Measure.lintegral_compProd (measurable_measure_prodMk_left (hs.preimage hΦ_meas))]
    have h_ha_lhs :
        (∫⁻ ha, ∫⁻ θ : EuclideanSpace ℝ (Fin K),
          (gaussianReal 0 1) (Prod.mk (ha, θ) ⁻¹' (Φ ⁻¹' s))
          ∂((Kernel.prodMkRight (Fin K)
            (itsPosteriorKernel (K := K) (N := N) (k := k) β lam)) ha)
          ∂(P.map (fun ω ↦ (Hk ω, M.act t ω)))) =
        ∫⁻ ha, ∫⁻ r : ℝ,
          c (e_step (ha, r)) *
            ∫⁻ θ : EuclideanSpace ℝ (Fin K),
              (Prod.mk (e_step (ha, r)) ⁻¹' s).indicator
                (itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam (e_step (ha, r))) θ
            ∂volume ∂volume ∂(P.map (fun ω ↦ (Hk ω, M.act t ω))) :=
      lintegral_congr fun ha ↦ succ_step_slice_eval β lam hs ha
    rw [h_ha_lhs]
    have h_outer_meas : Measurable (fun h' :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ↦
        c h' * ∫⁻ θ : EuclideanSpace ℝ (Fin K),
          (Prod.mk h' ⁻¹' s).indicator
            (itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam h') θ ∂volume) := by
      refine hc_meas.mul ?_
      have heq : (fun h' : (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin (k + 1) → Fin K × ℝ)) ↦
            ∫⁻ θ : EuclideanSpace ℝ (Fin K),
              (Prod.mk h' ⁻¹' s).indicator
                (itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam h') θ ∂volume) =
          fun h' ↦ ∫⁻ θ : EuclideanSpace ℝ (Fin K),
            s.indicator (Function.uncurry
              (@itsHistoryWeight K N (k + 1) β lam)) (h', θ) ∂volume := by
        ext h'; refine lintegral_congr fun θ ↦ ?_
        by_cases hmem : (h', θ) ∈ s <;> simp [hmem]
      rw [heq]
      exact ((measurable_itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam).indicator
        hs).lintegral_prod_right'
    dsimp only [ν]
    rw [lintegral_map h_outer_meas e_step.measurable]
    exact (lintegral_prod (fun z ↦ c (e_step z) * ∫⁻ θ : EuclideanSpace ℝ (Fin K),
      (Prod.mk (e_step z) ⁻¹' s).indicator
        (itsHistoryWeight (K := K) (N := N) (k := k + 1) β lam (e_step z)) θ ∂volume)
      (h_outer_meas.comp e_step.measurable).aemeasurable).symm
  exact condDistrib_ae_eq_of_measure_eq_compProd hHk1_meas.aemeasurable M.hθ_meas.aemeasurable
    hcomp_Hk1_prod

/-- Inductive Bayes posterior disintegration on `InformedTSDisintegrationData`. -/
theorem condDistrib_theta_history_ae_eq_itsPosteriorKernel_of_data {K N T : ℕ} {β lam : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSDisintegrationData K N T β lam P) (k : ℕ) (hk : k ≤ T) :
    condDistrib M.θ (M.history k hk) P =ᵐ[P.map (M.history k hk)]
      itsPosteriorKernel (K := K) (N := N) (k := k) β lam := by
  induction k with
  | zero => exact condDistrib_theta_history_zero_of_data M
  | succ k ih => exact condDistrib_theta_history_succ M k hk (ih (Nat.le_of_succ_le hk))

/-- Inductive Bayes posterior disintegration over all rounds $0 \le k \le T$ (`algorithm.tex`,
Eq. `eqn:posterior_update`, and `theory.tex` §4.3):
$\mathrm{condDistrib}(\theta \mid H_k) = \mathrm{itsPosteriorKernel}$ almost everywhere. -/
theorem condDistrib_theta_history_ae_eq_itsPosteriorKernel {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSGaussianModel K N T β lam P) (k : ℕ) (hk : k ≤ T) :
    condDistrib M.θ (M.history k hk) P =ᵐ[P.map (M.history k hk)]
      itsPosteriorKernel (K := K) (N := N) (k := k) β lam :=
  condDistrib_theta_history_ae_eq_itsPosteriorKernel_of_data M.toDisintegrationData k hk

/-- Every coordinate $\theta_a$ ($a \in [K]$) is $1$-sub-Gaussian under the regular conditional
posterior distribution $\mathrm{condDistrib}(\theta \mid H_t)$ for almost every history $H_t$. -/
theorem hasSubgaussianMGF_posterior_coord_of_model {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSGaussianModel K N T β lam P) (t : Fin T) :
    ∀ᵐ h ∂(P.map (M.history t.val (le_of_lt t.isLt))),
      ∀ a : Fin K,
        let μ := condDistrib M.θ (M.history t.val (le_of_lt t.isLt)) P h
        HasSubgaussianMGF
          (fun x : EuclideanSpace ℝ (Fin K) ↦ x.ofLp a - ∫ y, y.ofLp a ∂μ) 1 μ := by
  filter_upwards [condDistrib_theta_history_ae_eq_itsPosteriorKernel M t.val (le_of_lt t.isLt)]
    with h hh a
  rw [hh, itsPosteriorKernel_apply]
  exact hasSubgaussianMGF_itsPosteriorMeasure_coord β M.hlam h.1.1 h.1.2
    (fun s ↦ (h.2 s).1) (fun s ↦ (h.2 s).2) a

end InductivePosteriorDisintegration

end Papers.arxiv_2302_03319
