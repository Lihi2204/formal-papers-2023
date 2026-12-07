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

public import Papers.arxiv_2302_03319.RegretDecomposition
public import Papers.arxiv_2302_03319.InformedTSDisintegration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Bandit Reduction and Sequential Non-Vacuity for Informed Thompson Sampling

Establishes the conversion from `InformedTSGaussianModel` to `ThompsonSamplingBandit`
(`InformedTSGaussianModel.toThompsonSamplingBandit`) and constructs a concrete sequential
`Measure.compProd` probability space inhabiting `InformedTSGaussianModel K N T β lam P` for
every $K \ge 1$, $N, T \in \mathbb{N}$, $\beta \in \mathbb{R}$, and $\lambda > 0$
(`exists_informedTSGaussianModel`).

## Main declarations

- `Papers.«arxiv-2302.03319».InformedTSGaussianModel.toThompsonSamplingBandit`: embeds an
  `InformedTSGaussianModel` into the general `ThompsonSamplingBandit` framework with
  $v_\theta = v_\eta = 1$.
- `Papers.«arxiv-2302.03319».exists_informedTSGaussianModel`: explicit sequential
  `Measure.compProd` construction proving non-vacuity of `InformedTSGaussianModel`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory

section BanditReduction

private lemma integrable_euc_coord_abs_sum {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSGaussianModel K N T β lam P) :
    Integrable (fun ω ↦ ∑ i : Fin K, |(M.θ ω).ofLp i|) P := by
  have hcoord : ∀ i : Fin K, Integrable (fun ω ↦ |(M.θ ω).ofLp i|) P := fun i ↦ by
    have hlaw := M.hθ_law i
    have hi : Integrable (fun ω ↦ (M.θ ω).ofLp i) P :=
      (integrable_map_measure aestronglyMeasurable_id hlaw.aemeasurable).mp
        (hlaw.map_eq ▸ memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
    exact hi.norm
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hcoord a).add ih

/-- Conversion of an `InformedTSGaussianModel` into the general `ThompsonSamplingBandit`
model with variance proxies $v_\theta = 1$ (from 1-strong log-concavity of the iTS posterior) and
$v_\eta = 1$ (from standard Gaussian online reward noise). -/
noncomputable def InformedTSGaussianModel.toThompsonSamplingBandit
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    ThompsonSamplingBandit Ω ((Fin N → Fin K) × (Fin N → ℝ)) (Fin K) T P (stdBasisArm K) where
  θ := M.θ
  optimalArm := fun ω ↦ M.optArmFn (M.θ ω)
  D₀ := fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω)
  act := M.act
  rew := M.rew
  vθ := 1
  vη := 1
  hv_pos := by norm_num
  hθ_meas := M.hθ_meas
  hθ_int := by
    have hsum_int := integrable_euc_coord_abs_sum M
    refine hsum_int.mono' M.hθ_meas.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖M.θ ω‖
        = √(∑ i : Fin K, |(M.θ ω).ofLp i| ^ 2) := by
          rw [EuclideanSpace.norm_eq]
          simp [Real.norm_eq_abs]
      _ ≤ √((∑ i : Fin K, |(M.θ ω).ofLp i|) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      _ = ∑ i : Fin K, |(M.θ ω).ofLp i| :=
          Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  hopt_meas := M.hopt_meas.comp M.hθ_meas
  hopt := M.hopt
  hD₀_meas := (Measurable.of_eval M.hdemo_meas).prodMk (Measurable.of_eval M.hdemo_rew_meas)
  hact_meas := M.hact_meas
  hrew_meas := M.hrew_meas
  hrew_int := fun t ↦ by
    have hsum_int := integrable_euc_coord_abs_sum M
    have hact_θ_int : Integrable (fun ω ↦ (M.θ ω).ofLp (M.act t ω)) P := by
      refine hsum_int.mono'
        (measurable_euc_apply_action M.hθ_meas (M.hact_meas t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun i _ ↦ abs_nonneg ((M.θ ω).ofLp i))
        (Finset.mem_univ (M.act t ω))
    have hnoise_law := M.honline_noise_law t
    have hnoise_int : Integrable (M.onlineNoise t) P :=
      (integrable_map_measure aestronglyMeasurable_id hnoise_law.aemeasurable).mp
        (hnoise_law.map_eq ▸ memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
    have hrew_eq : M.rew t = fun ω ↦ (M.θ ω).ofLp (M.act t ω) + M.onlineNoise t ω := by
      ext ω
      simp [InformedTSGaussianModel.onlineNoise_apply]
    rw [hrew_eq]
    exact hact_θ_int.add hnoise_int
  hcond_indep := fun t ↦ by
    let proj : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K →
        EuclideanSpace ℝ (Fin K) × Fin K := fun p ↦ (p.1, p.2.2)
    have hproj : Measurable proj := measurable_fst.prodMk measurable_snd.snd
    exact (M.act_condIndepFun t).comp hproj measurable_id
  hprob_match := M.hprob_match
  hnoise_indep := fun t ↦ by
    let proj :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin t.val → Fin K × ℝ)) ×
          EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K × Fin K →
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin t.val → Fin K × ℝ)) ×
          EuclideanSpace ℝ (Fin K) × Fin K × Fin K :=
      fun q ↦ (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2)
    have hproj : Measurable proj :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    let shift : ℝ → ℝ := id
    have hind := (M.honline_noise_indep t).comp hproj measurable_id
    have h1 : (proj ∘ fun ω ↦
        (historyWithOffline (fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω))
          (fun s ω ↦ (M.act s ω, M.rew s ω)) t.val (le_of_lt t.isLt) ω,
          M.θ ω, M.ϑ ω, M.optArmFn (M.θ ω), M.act t ω)) =
        fun ω ↦
          (historyWithOffline (fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω))
            (fun s ω ↦ (M.act s ω, M.rew s ω)) t.val (le_of_lt t.isLt) ω,
            M.θ ω, M.optArmFn (M.θ ω), M.act t ω) := rfl
    have h2 : (id ∘ fun ω ↦ M.rew t ω - (M.θ ω).ofLp (M.act t ω)) =
        fun ω ↦ M.rew t ω - actionMeanReward (stdBasisArm K) (M.θ ω) (M.act t ω) := by
      ext ω
      simp [actionMeanReward_stdBasisArm]
    rwa [h1, h2] at hind
  hnoise_mean := fun t ↦ by
    simp only [actionMeanReward_stdBasisArm]
    have hlaw := M.honline_noise_law t
    change ∫ ω, M.onlineNoise t ω ∂P = 0
    rw [M.onlineNoise_def, hlaw.integral_eq, integral_id_gaussianReal]
  hnoise_subg := fun t ↦ by
    simp only [actionMeanReward_stdBasisArm]
    have hlaw := M.honline_noise_law t
    change HasSubgaussianMGF (M.onlineNoise t) 1 P
    rw [M.onlineNoise_def]
    refine (HasSubgaussianMGF.id_map_iff hlaw.aemeasurable).mp ?_
    rw [hlaw.map_eq]
    refine ⟨fun s ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s,
      fun s ↦ ?_⟩
    have hmgf : mgf id (gaussianReal 0 1) s = Real.exp (((1 : ℝ≥0) : ℝ) * s ^ 2 / 2) := by
      simpa using congrArg (fun f ↦ f s) (mgf_id_gaussianReal (μ := 0) (v := 1))
    exact le_of_eq hmgf
  hpost_subg := fun t ↦ by
    filter_upwards [hasSubgaussianMGF_posterior_coord_of_model M t] with h hh a
    simpa only [InformedTSGaussianModel.history_def, actionMeanReward_stdBasisArm] using hh a

@[simp]
theorem InformedTSGaussianModel.toThompsonSamplingBandit_θ
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    M.toThompsonSamplingBandit.θ = M.θ := by rfl

@[simp]
theorem InformedTSGaussianModel.toThompsonSamplingBandit_optimalArm
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    M.toThompsonSamplingBandit.optimalArm = fun ω ↦ M.optArmFn (M.θ ω) := by rfl

@[simp]
theorem InformedTSGaussianModel.toThompsonSamplingBandit_D₀
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    M.toThompsonSamplingBandit.D₀ =
      fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω) := by rfl

@[simp]
theorem InformedTSGaussianModel.toThompsonSamplingBandit_act
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    M.toThompsonSamplingBandit.act = M.act := by rfl

@[simp]
theorem InformedTSGaussianModel.toThompsonSamplingBandit_rew
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    M.toThompsonSamplingBandit.rew = M.rew := by rfl

@[simp]
theorem InformedTSGaussianModel.toThompsonSamplingBandit_vθ
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    M.toThompsonSamplingBandit.vθ = 1 := by rfl

@[simp]
theorem InformedTSGaussianModel.toThompsonSamplingBandit_vη
    {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    (M : InformedTSGaussianModel K N T β lam P) :
    M.toThompsonSamplingBandit.vη = 1 := by rfl

end BanditReduction

section NonVacuityConstruction

private noncomputable def argmaxCoords : ∀ {K : ℕ}, 1 ≤ K → (Fin K → ℝ) → Fin K
  | 0, hK, _ => absurd hK (by omega)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | K + 2, _, ω =>
    let rest := argmaxCoords (K := K + 1) (by omega) (Fin.tail ω)
    if ω (Fin.succ rest) ≤ ω 0 then 0 else Fin.succ rest

private lemma measurable_argmaxCoords : ∀ {K : ℕ} (hK : 1 ≤ K),
    Measurable (argmaxCoords hK)
  | 0, hK => absurd hK (by omega)
  | 1, _ => measurable_const
  | K + 2, _ => by
    have ih := measurable_argmaxCoords (K := K + 1) (by omega)
    have htail : Measurable (Fin.tail : (Fin (K + 2) → ℝ) → (Fin (K + 1) → ℝ)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.succ i)
    have hrest : Measurable fun ω : Fin (K + 2) → ℝ ↦
        Fin.succ (argmaxCoords (K := K + 1) (by omega) (Fin.tail ω)) :=
      (Measurable.of_discrete (f := Fin.succ)).comp (ih.comp htail)
    have heval : Measurable fun ω : Fin (K + 2) → ℝ ↦
        ω (Fin.succ (argmaxCoords (K := K + 1) (by omega) (Fin.tail ω))) := by
      rw [show (fun ω : Fin (K + 2) → ℝ ↦
            ω (Fin.succ (argmaxCoords (K := K + 1) (by omega) (Fin.tail ω)))) =
          fun ω ↦ ∑ i : Fin (K + 2),
            if Fin.succ (argmaxCoords (K := K + 1) (by omega) (Fin.tail ω)) = i
            then ω i else 0 by
              ext ω; simp]
      exact Finset.measurable_sum _ fun i _ ↦
        Measurable.ite (hrest (measurableSet_singleton i)) (measurable_pi_apply i) measurable_const
    exact Measurable.ite (measurableSet_le heval (measurable_pi_apply 0)) measurable_const hrest

private lemma argmaxCoords_ge : ∀ {K : ℕ} (hK : 1 ≤ K) (ω : Fin K → ℝ) (a : Fin K),
    ω a ≤ ω (argmaxCoords hK ω)
  | 0, hK, _, _ => absurd hK (by omega)
  | 1, _, ω, a => by rw [Fin.eq_zero a]; rfl
  | K + 2, _, ω, a => by
    dsimp only [argmaxCoords]
    split_ifs with h
    · refine Fin.cases le_rfl (fun b ↦ ?_) a
      exact (argmaxCoords_ge (K := K + 1) (by omega) (Fin.tail ω) b).trans h
    · refine Fin.cases (le_of_lt (not_le.mp h)) (fun b ↦ ?_) a
      exact argmaxCoords_ge (K := K + 1) (by omega) (Fin.tail ω) b

private noncomputable def argmaxArm {K : ℕ} (hK : 1 ≤ K) (θ : EuclideanSpace ℝ (Fin K)) : Fin K :=
  argmaxCoords hK (fun i ↦ θ.ofLp i)

private lemma measurable_argmaxArm {K : ℕ} (hK : 1 ≤ K) : Measurable (argmaxArm hK) :=
  (measurable_argmaxCoords hK).comp (Measurable.of_eval measurable_euc_ofLp_local)

private lemma argmaxArm_optimal {K : ℕ} (hK : 1 ≤ K) (θ : EuclideanSpace ℝ (Fin K)) (a : Fin K) :
    actionMeanReward (stdBasisArm K) θ a ≤ actionMeanReward (stdBasisArm K) θ (argmaxArm hK θ) := by
  simp only [actionMeanReward_stdBasisArm, argmaxArm]
  exact argmaxCoords_ge hK (fun i ↦ θ.ofLp i) a

private abbrev BaseSpace (K N : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × ((Fin N → Fin K) × (Fin N → ℝ))

private abbrev StateSpace (K N k : ℕ) : Type :=
  BaseSpace K N × (Fin k → Fin K × ℝ)

private noncomputable def priorVar (lam : ℝ) : ℝ≥0 :=
  ⟨1 / lam ^ 2, by positivity⟩

private noncomputable def priorThetaMeasure (K : ℕ) : Measure (EuclideanSpace ℝ (Fin K)) :=
  (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1).map (WithLp.toLp 2)

private noncomputable def priorDeltaMeasure (K : ℕ) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin K)) :=
  (Measure.pi fun _ : Fin K ↦ gaussianReal 0 (priorVar lam)).map (WithLp.toLp 2)

private noncomputable def priorPairMeasure (K : ℕ) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) :=
  ((priorThetaMeasure K).prod (priorDeltaMeasure K lam)).map (fun p ↦ (p.1, p.1 + p.2))

private lemma isProbabilityMeasure_priorThetaMeasure (K : ℕ) :
    IsProbabilityMeasure (priorThetaMeasure K) :=
  (Measure.isProbabilityMeasure_map_iff
    (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.aemeasurable).mpr inferInstance

private lemma isProbabilityMeasure_priorDeltaMeasure (K : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (priorDeltaMeasure K lam) :=
  (Measure.isProbabilityMeasure_map_iff
    (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.aemeasurable).mpr inferInstance

private lemma isProbabilityMeasure_priorPairMeasure (K : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (priorPairMeasure K lam) := by
  have := isProbabilityMeasure_priorThetaMeasure K
  have := isProbabilityMeasure_priorDeltaMeasure K lam
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_fst.add measurable_snd)).aemeasurable).mpr inferInstance

private noncomputable def demoActionsKernel (K N : ℕ) (_hK : 1 ≤ K) (β : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) (Fin N → Fin K) where
  toFun p := ∑ a : Fin N → Fin K,
    ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (a n)) • Measure.dirac a
  measurable' := by
    classical
    rw [Measure.measurable_measure]
    intro s _
    have hrew : (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        (∑ a : Fin N → Fin K,
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (a n)) •
            Measure.dirac a) s) =
        fun p ↦ ∑ a : Fin N → Fin K, if a ∈ s then
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (a n)) else 0 := by
      ext p
      simp only [sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (Set.toFinite s).measurableSet, Set.indicator_apply, Pi.one_apply,
        mul_ite, mul_one, mul_zero]
    rw [hrew]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    by_cases ha : a ∈ s
    · simp only [ha, ↓reduceIte]
      refine ENNReal.continuous_ofReal.measurable.comp
        (Finset.measurable_prod Finset.univ fun n _ ↦ ?_)
      simp_rw [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_euc_ofLp_local (a n)).comp measurable_snd))).div
        (Finset.measurable_sum Finset.univ fun b _ ↦
          Real.continuous_exp.measurable.comp
            (measurable_const.mul ((measurable_euc_ofLp_local b).comp measurable_snd)))
    · simp only [ha, ↓reduceIte, measurable_const]

private lemma demoActionsKernel_apply {K N : ℕ} {hK : 1 ≤ K} {β : ℝ}
    (p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) (a : Fin N → Fin K) :
    demoActionsKernel K N hK β p {a} =
      ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (a n)) := by
  classical
  simp only [demoActionsKernel, Kernel.coe_mk, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma isMarkovKernel_demoActionsKernel (K N : ℕ) (hK : 1 ≤ K) (β : ℝ) :
    IsMarkovKernel (demoActionsKernel K N hK β) := by
  classical
  refine ⟨fun p ↦ ⟨?_⟩⟩
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  simp only [demoActionsKernel, Kernel.coe_mk, sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Finset.prod_nonneg fun n _ ↦
    softmaxExpertProb_nonneg β (stdBasisArm K) p.2 (a n))]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Fin K) ↦
    softmaxExpertProb β (stdBasisArm K) p.2 b)]
  simp_rw [softmaxExpertProb_sum_eq_one, Finset.prod_const_one, ENNReal.ofReal_one]

private noncomputable def baseMeasure (K N : ℕ) (hK : 1 ≤ K) (β lam : ℝ) :
    Measure (BaseSpace K N) :=
  let _ := isProbabilityMeasure_priorPairMeasure K lam
  let _ := isMarkovKernel_demoActionsKernel K N hK β
  ((priorPairMeasure K lam ⊗ₘ demoActionsKernel K N hK β).prod
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)).map
    (fun q ↦ (q.1.1, (q.1.2, fun n ↦ q.1.1.1.ofLp (q.1.2 n) + q.2 n)))

private lemma measurable_baseMap (K N : ℕ) :
    Measurable (fun q : ((EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ×
        (Fin N → Fin K)) × (Fin N → ℝ) ↦
      (q.1.1, (q.1.2, fun n ↦ q.1.1.1.ofLp (q.1.2 n) + q.2 n))) := by
  refine measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk (Measurable.of_eval fun n ↦ ?_))
  exact (measurable_euc_apply_action measurable_fst.fst.fst
    ((measurable_pi_apply n).comp measurable_fst.snd)).add
    ((measurable_pi_apply n).comp measurable_snd)

private lemma isProbabilityMeasure_baseMeasure (K N : ℕ) (hK : 1 ≤ K) (β lam : ℝ) :
    IsProbabilityMeasure (baseMeasure K N hK β lam) := by
  have := isProbabilityMeasure_priorPairMeasure K lam
  have := isMarkovKernel_demoActionsKernel K N hK β
  exact (Measure.isProbabilityMeasure_map_iff (measurable_baseMap K N).aemeasurable).mpr
    inferInstance

private def histOfState {K N : ℕ} (k : ℕ) (s : StateSpace K N k) :
    ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ) :=
  (s.1.2, s.2)

private lemma measurable_histOfState {K N : ℕ} (k : ℕ) :
    Measurable (histOfState (K := K) (N := N) k) :=
  measurable_fst.snd.prodMk measurable_snd

private noncomputable def actKernel {K N : ℕ} (hK : 1 ≤ K) (β lam : ℝ) (k : ℕ) :
    Kernel (StateSpace K N k) (Fin K) :=
  ((itsPosteriorKernel (K := K) (N := N) (k := k) β lam).map (argmaxArm hK)).comap
    (histOfState k) (measurable_histOfState k)

private lemma isMarkovKernel_actKernel {K N : ℕ} (hK : 1 ≤ K) (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) : IsMarkovKernel (actKernel (K := K) (N := N) hK β lam k) := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have := isMarkovKernel_itsPosteriorKernel (K := K) (N := N) (k := k) β hlam
  have : IsMarkovKernel ((itsPosteriorKernel (K := K) (N := N) (k := k) β lam).map
      (argmaxArm hK)) :=
    Kernel.IsMarkovKernel.map _ (measurable_argmaxArm hK)
  exact Kernel.IsMarkovKernel.comap _ (measurable_histOfState k)

private noncomputable def stepMap {K N : ℕ} (k : ℕ) :
    (StateSpace K N k × Fin K) × ℝ → StateSpace K N (k + 1) :=
  fun q ↦ (q.1.1.1, Fin.snoc q.1.1.2 (q.1.2, q.1.1.1.1.1.ofLp q.1.2 + q.2))

private lemma measurable_stepMap {K N : ℕ} (k : ℕ) :
    Measurable (stepMap (K := K) (N := N) k) := by
  refine measurable_fst.fst.fst.prodMk (Measurable.of_eval fun j : Fin (k + 1) ↦ ?_)
  induction j using Fin.lastCases with
  | last =>
      simp only [Fin.snoc_last]
      exact measurable_fst.snd.prodMk
        ((measurable_euc_apply_action measurable_fst.fst.fst.fst.fst measurable_fst.snd).add
          measurable_snd)
  | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_fst.fst.snd

private noncomputable def trajMeasure (K N : ℕ) (hK : 1 ≤ K) (β lam : ℝ) :
    (k : ℕ) → Measure (StateSpace K N k)
  | 0 => (baseMeasure K N hK β lam).map (fun b ↦ (b, Fin.elim0))
  | k + 1 =>
      let _ := isProbabilityMeasure_baseMeasure K N hK β lam
      ((trajMeasure K N hK β lam k ⊗ₘ actKernel hK β lam k).prod (gaussianReal 0 1)).map
        (stepMap k)

private lemma isProbabilityMeasure_trajMeasure (K N : ℕ) (hK : 1 ≤ K) (β : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : ∀ k : ℕ, IsProbabilityMeasure (trajMeasure K N hK β lam k)
  | 0 => by
      have := isProbabilityMeasure_baseMeasure K N hK β lam
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_id.prodMk measurable_const).aemeasurable).mpr inferInstance
  | k + 1 => by
      have := isProbabilityMeasure_trajMeasure K N hK β hlam k
      have := isMarkovKernel_actKernel (K := K) (N := N) hK β hlam k
      exact (Measure.isProbabilityMeasure_map_iff (measurable_stepMap k).aemeasurable).mpr
        inferInstance

private def prefixState {K N : ℕ} (m k : ℕ) (hm : m ≤ k) (s : StateSpace K N k) :
    StateSpace K N m :=
  (s.1, fun j ↦ s.2 ⟨j.1, j.2.trans_le hm⟩)

private lemma measurable_prefixState {K N : ℕ} (m k : ℕ) (hm : m ≤ k) :
    Measurable (prefixState (K := K) (N := N) m k hm) :=
  measurable_fst.prodMk (Measurable.of_eval fun j : Fin m ↦
    (measurable_pi_apply (⟨j.1, j.2.trans_le hm⟩ : Fin k)).comp measurable_snd)

private lemma trajMeasure_map_prefixState_succ (K N : ℕ) (hK : 1 ≤ K) (β : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (k : ℕ) :
    (trajMeasure K N hK β lam (k + 1)).map (prefixState k (k + 1) (Nat.le_succ k)) =
      trajMeasure K N hK β lam k := by
  have := isProbabilityMeasure_trajMeasure K N hK β hlam k
  have := isMarkovKernel_actKernel (K := K) (N := N) hK β hlam k
  have hcomp : prefixState (K := K) (N := N) k (k + 1) (Nat.le_succ k) ∘ stepMap k =
      Prod.fst ∘ Prod.fst := by
    ext q : 1
    refine Prod.ext rfl (funext fun j ↦ ?_)
    have hj : (⟨j.1, j.2.trans_le (Nat.le_succ k)⟩ : Fin (k + 1)) = j.castSucc := rfl
    simp only [Function.comp_apply, prefixState, stepMap, hj, Fin.snoc_castSucc]
  rw [trajMeasure, Measure.map_map (measurable_prefixState k (k + 1) (Nat.le_succ k))
    (measurable_stepMap k), hcomp, ← Measure.map_map measurable_fst measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]
  exact Measure.fst_compProd (trajMeasure K N hK β lam k) (actKernel hK β lam k)

private lemma trajMeasure_map_prefixState (K N : ℕ) (hK : 1 ≤ K) (β : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : ∀ {m k : ℕ} (hm : m ≤ k),
    (trajMeasure K N hK β lam k).map (prefixState m k hm) = trajMeasure K N hK β lam m := by
  intro m k
  induction k with
  | zero =>
      intro hm
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      have hid : prefixState (K := K) (N := N) 0 0 (le_refl 0) = id := by
        ext s : 1
        exact Prod.ext rfl (funext fun j ↦ Fin.elim0 j)
      rw [hid, Measure.map_id]
  | succ k ih =>
      intro hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · have hid : prefixState (K := K) (N := N) (k + 1) (k + 1) (le_refl (k + 1)) = id := by
          ext s : 1
          exact Prod.ext rfl (funext fun j ↦ rfl)
        rw [hid, Measure.map_id]
      · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hcomp : prefixState (K := K) (N := N) m (k + 1) hm =
            prefixState m k hmk ∘ prefixState k (k + 1) (Nat.le_succ k) := rfl
        rw [hcomp, ← Measure.map_map (measurable_prefixState m k hmk)
          (measurable_prefixState k (k + 1) (Nat.le_succ k)),
          trajMeasure_map_prefixState_succ K N hK β hlam k, ih hmk]

private lemma trajMeasure_map_fst_eq_baseMeasure (K N T : ℕ) (hK : 1 ≤ K) (β : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    (trajMeasure K N hK β lam T).map Prod.fst = baseMeasure K N hK β lam := by
  have hcomp : (Prod.fst : StateSpace K N T → BaseSpace K N) =
      Prod.fst ∘ prefixState 0 T (Nat.zero_le T) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_prefixState 0 T (Nat.zero_le T)),
    trajMeasure_map_prefixState K N hK β hlam (Nat.zero_le T), trajMeasure]
  let mk0 : BaseSpace K N → BaseSpace K N × (Fin 0 → Fin K × ℝ) := fun b ↦ (b, Fin.elim0)
  have hmk0 : Measurable mk0 := measurable_id.prodMk measurable_const
  change ((baseMeasure K N hK β lam).map mk0).map Prod.fst = _
  rw [Measure.map_map measurable_fst hmk0]
  have hfst : (Prod.fst : BaseSpace K N × (Fin 0 → Fin K × ℝ) → BaseSpace K N) ∘ mk0 = id := rfl
  rw [hfst, Measure.map_id]

private def unpackState {K N : ℕ} (k : ℕ) (s : StateSpace K N (k + 1)) :
    (StateSpace K N k × Fin K) × ℝ :=
  (((s.1, Fin.init s.2), (s.2 (Fin.last k)).1),
    (s.2 (Fin.last k)).2 - s.1.1.1.ofLp (s.2 (Fin.last k)).1)

private lemma measurable_unpackState {K N : ℕ} (k : ℕ) :
    Measurable (unpackState (K := K) (N := N) k) := by
  refine ((measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦
      (measurable_pi_apply i.castSucc).comp measurable_snd)).prodMk
    (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd))).prodMk ?_
  have hrew : Measurable (fun s : StateSpace K N (k + 1) ↦ (s.2 (Fin.last k)).2) :=
    measurable_snd.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
  have hact : Measurable (fun s : StateSpace K N (k + 1) ↦ (s.2 (Fin.last k)).1) :=
    measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
  exact hrew.sub (measurable_euc_apply_action measurable_fst.fst.fst hact)

private lemma trajMeasure_succ_map_unpackState (K N : ℕ) (hK : 1 ≤ K) (β lam : ℝ)
    (k : ℕ) :
    (trajMeasure K N hK β lam (k + 1)).map (unpackState k) =
      (trajMeasure K N hK β lam k ⊗ₘ actKernel hK β lam k).prod (gaussianReal 0 1) := by
  have hcomp : unpackState (K := K) (N := N) k ∘ stepMap k = id := by
    ext ⟨⟨s, a⟩, η⟩ : 1
    simp [unpackState, stepMap, Fin.init_snoc]
  rw [trajMeasure, Measure.map_map (measurable_unpackState k) (measurable_stepMap k), hcomp,
    Measure.map_id]

/-- Non-vacuity of `InformedTSGaussianModel`: for every $K \ge 1$, $N, T \in \mathbb{N}$,
$\beta \in \mathbb{R}$, and $\lambda > 0$, there exists a concrete standard Borel probability
space $(\Omega, P)$ inhabiting `InformedTSGaussianModel K N T β lam P` via sequential
`Measure.compProd` construction (`setting.tex`, `algorithm.tex`, `theory.tex` §4.3). -/
theorem exists_informedTSGaussianModel {K N T : ℕ} {β lam : ℝ} (hK : 1 ≤ K) (hlam : 0 < lam) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      Nonempty (InformedTSGaussianModel K N T β lam P) := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let _ : NeZero K := ⟨by omega⟩
  have hStdBase : StandardBorelSpace (BaseSpace K N) :=
    @StandardBorelSpace.prod _ _ _ _
      (@StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance)
      (@StandardBorelSpace.prod _ _ _ _ inferInstance inferInstance)
  have hStdState : ∀ k : ℕ, StandardBorelSpace (StateSpace K N k) := fun k ↦
    @StandardBorelSpace.prod _ _ _ _ hStdBase inferInstance
  let Ω : Type := StateSpace K N T
  let instM : MeasurableSpace Ω := inferInstance
  have hStdΩ : StandardBorelSpace Ω := hStdState T
  let P : Measure Ω := trajMeasure K N hK β lam T
  have : IsProbabilityMeasure P := isProbabilityMeasure_trajMeasure K N hK β hlam T
  let optArmFn : EuclideanSpace ℝ (Fin K) → Fin K := argmaxArm hK
  have hopt_meas : Measurable optArmFn := measurable_argmaxArm hK
  let θ : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ ω.1.1.1
  let ϑ : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ ω.1.1.2
  let demoActions : Fin N → Ω → Fin K := fun n ω ↦ ω.1.2.1 n
  let demoRewards : Fin N → Ω → ℝ := fun n ω ↦ ω.1.2.2 n
  let act : Fin T → Ω → Fin K := fun t ω ↦ (ω.2 t).1
  let rew : Fin T → Ω → ℝ := fun t ω ↦ (ω.2 t).2
  have hθ_meas : Measurable θ := measurable_fst.fst.fst
  have hϑ_meas : Measurable ϑ := measurable_fst.fst.snd
  have hdemo_meas : ∀ n : Fin N, Measurable (demoActions n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_fst.snd.fst
  have hdemo_rew_meas : ∀ n : Fin N, Measurable (demoRewards n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_fst.snd.snd
  have hact_meas : ∀ t : Fin T, Measurable (act t) :=
    fun t ↦ measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
  have hrew_meas : ∀ t : Fin T, Measurable (rew t) :=
    fun t ↦ measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)
  have hP_fst : P.map Prod.fst = baseMeasure K N hK β lam :=
    trajMeasure_map_fst_eq_baseMeasure K N T hK β hlam
  have := isProbabilityMeasure_priorPairMeasure K lam
  have := isProbabilityMeasure_priorThetaMeasure K
  have := isProbabilityMeasure_priorDeltaMeasure K lam
  have := isMarkovKernel_demoActionsKernel K N hK β
  let μPA := priorPairMeasure K lam ⊗ₘ demoActionsKernel K N hK β
  let μBaseProd := μPA.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)
  have hbase_fst : (baseMeasure K N hK β lam).map Prod.fst = priorPairMeasure K lam := by
    rw [baseMeasure, Measure.map_map measurable_fst (measurable_baseMap K N)]
    have hcomp : (Prod.fst ∘ fun q : ((EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ×
        (Fin N → Fin K)) × (Fin N → ℝ) ↦
        (q.1.1, (q.1.2, fun n ↦ q.1.1.1.ofLp (q.1.2 n) + q.2 n))) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact Measure.fst_compProd (priorPairMeasure K lam) (demoActionsKernel K N hK β)
  let addPair : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) →
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) := fun p ↦ (p.1, p.1 + p.2)
  have haddPair : Measurable addPair := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hprior_θ : (priorPairMeasure K lam).map Prod.fst = priorThetaMeasure K := by
    change (((priorThetaMeasure K).prod (priorDeltaMeasure K lam)).map addPair).map Prod.fst = _
    rw [Measure.map_map measurable_fst haddPair]
    have hcomp : Prod.fst ∘ addPair = Prod.fst := rfl
    rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]
  let subPair : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) →
      EuclideanSpace ℝ (Fin K) := fun p ↦ p.2 - p.1
  have hsubPair : Measurable subPair := measurable_snd.sub measurable_fst
  have hprior_δ : (priorPairMeasure K lam).map subPair = priorDeltaMeasure K lam := by
    change (((priorThetaMeasure K).prod (priorDeltaMeasure K lam)).map addPair).map subPair = _
    rw [Measure.map_map hsubPair haddPair]
    have hcomp : subPair ∘ addPair = Prod.snd := by
      ext p; simp [subPair, addPair]
    rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]
  let coordsOfEuc : EuclideanSpace ℝ (Fin K) → (Fin K → ℝ) := fun x i ↦ x.ofLp i
  have hcoordsOfEuc : Measurable coordsOfEuc := Measurable.of_eval measurable_euc_ofLp_local
  have hP_fst2 : P.map ((Prod.fst : BaseSpace K N →
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ∘
      (Prod.fst : Ω → BaseSpace K N)) = priorPairMeasure K lam := by
    rw [← Measure.map_map measurable_fst measurable_fst, hP_fst, hbase_fst]
  have hθ_pi : P.map (fun ω (i : Fin K) ↦ (θ ω).ofLp i) =
      Measure.pi fun _ : Fin K ↦ gaussianReal 0 1 := by
    have h1 : (fun ω (i : Fin K) ↦ (θ ω).ofLp i) =
        (coordsOfEuc ∘ (Prod.fst : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) →
          EuclideanSpace ℝ (Fin K))) ∘ ((Prod.fst : BaseSpace K N →
          EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ∘
          (Prod.fst : Ω → BaseSpace K N)) := rfl
    rw [h1, ← Measure.map_map (hcoordsOfEuc.comp measurable_fst)
        (measurable_fst.comp measurable_fst), hP_fst2,
      ← Measure.map_map hcoordsOfEuc measurable_fst, hprior_θ, priorThetaMeasure,
      Measure.map_map hcoordsOfEuc (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable]
    have hid : (coordsOfEuc ∘ (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K))) = id :=
      rfl
    rw [hid, Measure.map_id]
  have hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P := fun i ↦ by
    refine ⟨((measurable_euc_ofLp_local i).comp hθ_meas).aemeasurable, ?_⟩
    let evalI : (Fin K → ℝ) → ℝ := fun x ↦ x i
    have hm_coords : Measurable (fun ω (j : Fin K) ↦ (θ ω).ofLp j) :=
      Measurable.of_eval fun j ↦ (measurable_euc_ofLp_local j).comp hθ_meas
    have hcomp : (fun ω ↦ (θ ω).ofLp i) = evalI ∘ (fun ω (j : Fin K) ↦ (θ ω).ofLp j) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hm_coords, hθ_pi,
      (measurePreserving_eval (fun _ : Fin K ↦ gaussianReal 0 1) i).map_eq]
  have hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ ((measurable_euc_ofLp_local i).comp hθ_meas).aemeasurable)).mpr ?_
    rw [show (fun ω i ↦ ((fun θ ↦ θ.ofLp i) ∘ θ) ω) = fun ω i ↦ (θ ω).ofLp i from rfl, hθ_pi]
    exact congrArg Measure.pi (funext fun i ↦ (hθ_law i).map_eq.symm)
  have hδ_pi : P.map (fun ω (i : Fin K) ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) =
      Measure.pi fun _ : Fin K ↦ gaussianReal 0 (priorVar lam) := by
    have h1 : (fun ω (i : Fin K) ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) =
        (coordsOfEuc ∘ subPair) ∘ ((Prod.fst : BaseSpace K N →
          EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ∘
          (Prod.fst : Ω → BaseSpace K N)) := rfl
    rw [h1, ← Measure.map_map (hcoordsOfEuc.comp hsubPair) (measurable_fst.comp measurable_fst),
      hP_fst2, ← Measure.map_map hcoordsOfEuc hsubPair, hprior_δ,
      priorDeltaMeasure, Measure.map_map hcoordsOfEuc
        (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable]
    have hid : (coordsOfEuc ∘ (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K))) = id :=
      rfl
    rw [hid, Measure.map_id]
  have hϑ_diff_law : ∀ i : Fin K,
      HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
        (gaussianReal 0 (priorVar lam)) P := fun i ↦ by
    refine ⟨(((measurable_euc_ofLp_local i).comp hϑ_meas).sub
      ((measurable_euc_ofLp_local i).comp hθ_meas)).aemeasurable, ?_⟩
    let evalI : (Fin K → ℝ) → ℝ := fun x ↦ x i
    have hm_coords : Measurable (fun ω (j : Fin K) ↦ (ϑ ω).ofLp j - (θ ω).ofLp j) :=
      Measurable.of_eval fun j ↦ ((measurable_euc_ofLp_local j).comp hϑ_meas).sub
        ((measurable_euc_ofLp_local j).comp hθ_meas)
    have hcomp : (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) =
        evalI ∘ (fun ω (j : Fin K) ↦ (ϑ ω).ofLp j - (θ ω).ofLp j) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hm_coords, hδ_pi]
    exact (measurePreserving_eval (fun _ : Fin K ↦ gaussianReal 0 (priorVar lam)) i).map_eq
  have hϑ_diff_iIndep : iIndepFun (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦
      (((measurable_euc_ofLp_local i).comp hϑ_meas).sub
        ((measurable_euc_ofLp_local i).comp hθ_meas)).aemeasurable)).mpr ?_
    rw [show (fun ω i ↦ ((fun θ ↦ θ.ofLp i) ∘ ϑ - (fun θ ↦ θ.ofLp i) ∘ θ) ω) =
        fun ω i ↦ (ϑ ω).ofLp i - (θ ω).ofLp i from rfl, hδ_pi]
    exact congrArg Measure.pi (funext fun i ↦ (hϑ_diff_law i).map_eq.symm)
  have hϑ_diff_indep : IndepFun θ (fun ω ↦ ϑ ω - θ ω) P := by
    have hm_pair : P.map (fun ω ↦ (θ ω, ϑ ω - θ ω)) =
        (P.map θ).prod (P.map (fun ω ↦ ϑ ω - θ ω)) := by
      have hmap_pair : P.map (fun ω ↦ (θ ω, ϑ ω - θ ω)) =
          ((priorThetaMeasure K).prod (priorDeltaMeasure K lam)) := by
        let pairDiff : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) →
            EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) := fun p ↦ (p.1, p.2 - p.1)
        have hpairDiff : Measurable pairDiff :=
          measurable_fst.prodMk (measurable_snd.sub measurable_fst)
        have hcomp1 : (fun ω : Ω ↦ (θ ω, ϑ ω - θ ω)) =
            pairDiff ∘ ((Prod.fst : BaseSpace K N →
              EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ∘
              (Prod.fst : Ω → BaseSpace K N)) := rfl
        rw [hcomp1, ← Measure.map_map hpairDiff (measurable_fst.comp measurable_fst), hP_fst2]
        change (((priorThetaMeasure K).prod (priorDeltaMeasure K lam)).map addPair).map pairDiff =
          _
        rw [Measure.map_map hpairDiff haddPair]
        have hid : pairDiff ∘ addPair = id := by
          ext p <;> simp [pairDiff, addPair]
        rw [hid, Measure.map_id]
      have hmap_θ : P.map θ = priorThetaMeasure K := by
        have hcomp' : θ = (Prod.fst : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) →
            EuclideanSpace ℝ (Fin K)) ∘ ((Prod.fst : BaseSpace K N →
            EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ∘
            (Prod.fst : Ω → BaseSpace K N)) := rfl
        rw [hcomp', ← Measure.map_map measurable_fst (measurable_fst.comp measurable_fst),
          hP_fst2, hprior_θ]
      have hmap_δ : P.map (fun ω ↦ ϑ ω - θ ω) = priorDeltaMeasure K lam := by
        have hcomp : (fun ω : Ω ↦ ϑ ω - θ ω) =
            subPair ∘ ((Prod.fst : BaseSpace K N →
              EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ∘
              (Prod.fst : Ω → BaseSpace K N)) := rfl
        rw [hcomp, ← Measure.map_map hsubPair (measurable_fst.comp measurable_fst),
          hP_fst2, hprior_δ]
      rw [hmap_pair, hmap_θ, hmap_δ]
    exact (indepFun_iff_map_prod_eq_prod_map_map hθ_meas.aemeasurable
      (hϑ_meas.sub hθ_meas).aemeasurable).mpr hm_pair
  have hdemo_cond : ∀ (E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))),
      MeasurableSet E → ∀ (a : Fin N → Fin K),
        P.real {ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
          ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' E,
            ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (a n) ∂P := by
    intro E hE a
    have hmap_pa : P.map (fun ω ↦ ((θ ω, ϑ ω), fun n ↦ demoActions n ω)) = μPA := by
      let projPA : BaseSpace K N →
          (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × (Fin N → Fin K) :=
        fun b ↦ (b.1, b.2.1)
      have hprojPA : Measurable projPA :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have h1 : (fun ω : Ω ↦ ((θ ω, ϑ ω), fun n ↦ demoActions n ω)) =
          projPA ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map hprojPA measurable_fst, hP_fst, baseMeasure,
        Measure.map_map hprojPA (measurable_baseMap K N)]
      have h2 : projPA ∘
          (fun q : ((EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × (Fin N → Fin K)) ×
            (Fin N → ℝ) ↦ (q.1.1, (q.1.2, fun n ↦ q.1.1.1.ofLp (q.1.2 n) + q.2 n))) =
          Prod.fst := rfl
      rw [h2, Measure.map_fst_prod, measure_univ, one_smul]
    have hmap_p : P.map (fun ω ↦ (θ ω, ϑ ω)) = priorPairMeasure K lam := by
      rw [show (fun ω : Ω ↦ (θ ω, ϑ ω)) = Prod.fst ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_fst measurable_fst, hP_fst, hbase_fst]
    have hpre_eq : {ω : Ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
        (fun ω ↦ ((θ ω, ϑ ω), fun n ↦ demoActions n ω)) ⁻¹' (E ×ˢ ({a} : Set (Fin N → Fin K))) := by
      ext ω; simp [funext_iff]
    rw [hpre_eq, ← map_measureReal_apply
        ((hθ_meas.prodMk hϑ_meas).prodMk (Measurable.of_eval hdemo_meas))
        (hE.prod (measurableSet_singleton a)), hmap_pa, Measure.real_def,
      Measure.compProd_apply (hE.prod (measurableSet_singleton a))]
    have hlhs : ∫⁻ p, demoActionsKernel K N hK β p
        (Prod.mk p ⁻¹' (E ×ˢ ({a} : Set (Fin N → Fin K)))) ∂(priorPairMeasure K lam) =
        ∫⁻ p, E.indicator (fun q ↦ ENNReal.ofReal (∏ n : Fin N,
          softmaxExpertProb β (stdBasisArm K) q.2 (a n))) p ∂(priorPairMeasure K lam) := by
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p ∈ E
      · have hpre : Prod.mk p ⁻¹' (E ×ˢ ({a} : Set (Fin N → Fin K))) = {a} := by
          ext b; simp [hp]
        rw [hpre, demoActionsKernel_apply, Set.indicator_of_mem hp]
      · have hpre : Prod.mk p ⁻¹' (E ×ˢ ({a} : Set (Fin N → Fin K))) = ∅ := by
          ext b; simp [hp]
        rw [hpre, measure_empty, Set.indicator_of_notMem hp]
    rw [hlhs]
    have hrhs_meas : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (a n)) := by
      refine Finset.measurable_prod Finset.univ fun n _ ↦ ?_
      simp_rw [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_euc_ofLp_local (a n)).comp measurable_snd))).div
        (Finset.measurable_sum Finset.univ fun b _ ↦
          Real.continuous_exp.measurable.comp
            (measurable_const.mul ((measurable_euc_ofLp_local b).comp measurable_snd)))
    have hrhs_nn : ∀ p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K),
        0 ≤ ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (a n) :=
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ softmaxExpertProb_nonneg _ _ _ _
    have hrhs_int : Integrable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (a n)) (priorPairMeasure K lam) :=
      Integrable.of_bound hrhs_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hrhs_nn p)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ softmaxExpertProb_nonneg _ _ _ _)
          (fun _ _ ↦ softmaxExpertProb_le_one _ _ _ _))
    rw [lintegral_indicator hE,
      ← ofReal_integral_eq_lintegral_ofReal hrhs_int.restrict (Filter.Eventually.of_forall hrhs_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hE fun p _ ↦ hrhs_nn p),
      ← hmap_p, setIntegral_map hE hrhs_meas.aestronglyMeasurable
        (hθ_meas.prodMk hϑ_meas).aemeasurable]
  have hdemo_noise_map :
      P.map (fun ω ↦ (((θ ω, ϑ ω), fun n ↦ demoActions n ω),
        fun n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))) = μBaseProd := by
    let unpackBase : BaseSpace K N →
        ((EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × (Fin N → Fin K)) ×
          (Fin N → ℝ) :=
      fun b ↦ ((b.1, b.2.1), fun n ↦ b.2.2 n - b.1.1.ofLp (b.2.1 n))
    have hunpack_meas : Measurable unpackBase :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (Measurable.of_eval fun n ↦ ((measurable_pi_apply n).comp (measurable_snd.comp
          measurable_snd)).sub (measurable_euc_apply_action measurable_fst.fst
          ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))))
    have hcomp1 : (fun ω : Ω ↦ (((θ ω, ϑ ω), fun n ↦ demoActions n ω),
        fun n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))) = unpackBase ∘ Prod.fst := rfl
    have hcomp2 : unpackBase ∘ (fun q : ((EuclideanSpace ℝ (Fin K) ×
        EuclideanSpace ℝ (Fin K)) × (Fin N → Fin K)) × (Fin N → ℝ) ↦
        (q.1.1, (q.1.2, fun n ↦ q.1.1.1.ofLp (q.1.2 n) + q.2 n))) = id := by
      ext q : 1
      simp [unpackBase]
    rw [hcomp1, ← Measure.map_map hunpack_meas measurable_fst, hP_fst, baseMeasure,
      Measure.map_map hunpack_meas (measurable_baseMap K N), hcomp2, Measure.map_id]
  have hdemo_noise_law : HasLaw (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P := by
    refine ⟨(Measurable.of_eval fun n ↦ (hdemo_rew_meas n).sub
      (measurable_euc_apply_action hθ_meas (hdemo_meas n))).aemeasurable, ?_⟩
    have hm_all : Measurable (fun ω ↦ (((θ ω, ϑ ω), fun n ↦ demoActions n ω),
        fun n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))) :=
      ((hθ_meas.prodMk hϑ_meas).prodMk (Measurable.of_eval hdemo_meas)).prodMk
        (Measurable.of_eval fun n ↦ (hdemo_rew_meas n).sub
          (measurable_euc_apply_action hθ_meas (hdemo_meas n)))
    have hcomp : (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω)) =
        Prod.snd ∘ (fun ω ↦ (((θ ω, ϑ ω), fun n ↦ demoActions n ω),
          fun n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hm_all, hdemo_noise_map,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hdemo_noise_indep : IndepFun (fun ω ↦ (θ ω, ϑ ω, fun n ↦ demoActions n ω))
      (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω)) P := by
    have hind_assoc : IndepFun (fun ω ↦ ((θ ω, ϑ ω), fun n ↦ demoActions n ω))
        (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω)) P := by
      have hm_left : Measurable (fun ω ↦ ((θ ω, ϑ ω), fun n ↦ demoActions n ω)) :=
        (hθ_meas.prodMk hϑ_meas).prodMk (Measurable.of_eval hdemo_meas)
      have hm_right : Measurable (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω)) :=
        Measurable.of_eval fun n ↦ (hdemo_rew_meas n).sub
          (measurable_euc_apply_action hθ_meas (hdemo_meas n))
      refine (indepFun_iff_map_prod_eq_prod_map_map hm_left.aemeasurable
        hm_right.aemeasurable).mpr ?_
      have hm_pair : P.map (fun ω ↦ (((θ ω, ϑ ω), fun n ↦ demoActions n ω),
          fun n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))) = μBaseProd :=
        hdemo_noise_map
      have hfst_pa : P.map (fun ω ↦ ((θ ω, ϑ ω), fun n ↦ demoActions n ω)) = μPA := by
        have hcomp : (fun ω : Ω ↦ ((θ ω, ϑ ω), fun n ↦ demoActions n ω)) =
            Prod.fst ∘ (fun ω ↦ (((θ ω, ϑ ω), fun n ↦ demoActions n ω),
              fun n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))) := rfl
        rw [hcomp, ← Measure.map_map measurable_fst (hm_left.prodMk hm_right),
          hdemo_noise_map, Measure.map_fst_prod, measure_univ, one_smul]
      rw [hm_pair, hfst_pa, hdemo_noise_law.map_eq]
    let reassoc : (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × (Fin N → Fin K) →
        EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × (Fin N → Fin K) :=
      fun p ↦ (p.1.1, p.1.2, p.2)
    have hreassoc : Measurable reassoc :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact hind_assoc.comp hreassoc measurable_id
  have hstep_unpack : ∀ t : Fin T,
      P.map (fun ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
        rew t ω - (θ ω).ofLp (act t ω))) =
      (trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val).prod
        (gaussianReal 0 1) := by
    intro t
    have hcomp : (fun ω : Ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
        rew t ω - (θ ω).ofLp (act t ω))) =
        unpackState t.val ∘ prefixState (t.val + 1) T (Nat.succ_le_of_lt t.isLt) := by
      ext ω : 1
      refine Prod.ext (Prod.ext (Prod.ext rfl (funext fun j ↦ ?_)) rfl) ?_
      · rfl
      · rfl
    rw [hcomp, ← Measure.map_map (measurable_unpackState t.val)
        (measurable_prefixState (t.val + 1) T (Nat.succ_le_of_lt t.isLt)),
      trajMeasure_map_prefixState K N hK β hlam (Nat.succ_le_of_lt t.isLt),
      trajMeasure_succ_map_unpackState K N hK β lam t.val]
  have honline_noise_law : ∀ t : Fin T,
      HasLaw (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) (gaussianReal 0 1) P := fun t ↦ by
    refine ⟨((hrew_meas t).sub (measurable_euc_apply_action hθ_meas (hact_meas t))).aemeasurable,
      ?_⟩
    have := isProbabilityMeasure_trajMeasure K N hK β hlam t.val
    have := isMarkovKernel_actKernel (K := K) (N := N) hK β hlam t.val
    have hpre_m : Measurable (fun ω : Ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
        rew t ω - (θ ω).ofLp (act t ω))) :=
      ((measurable_prefixState t.val T (le_of_lt t.isLt)).prodMk (hact_meas t)).prodMk
        ((hrew_meas t).sub (measurable_euc_apply_action hθ_meas (hact_meas t)))
    rw [show (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) =
        Prod.snd ∘ (fun ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
          rew t ω - (θ ω).ofLp (act t ω))) from rfl,
      ← Measure.map_map measurable_snd hpre_m, hstep_unpack t, Measure.map_snd_prod,
      measure_univ, one_smul]
  let H_fn : (t : Fin T) → Ω →
      ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin t.val → Fin K × ℝ) :=
    fun t ↦ historyWithOffline (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
      (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt)
  have hH_eq_pref : ∀ t : Fin T,
      H_fn t = histOfState t.val ∘ prefixState t.val T (le_of_lt t.isLt) := by
    intro t
    ext ω : 1
    simp [H_fn, histOfState, prefixState, historyWithOffline_def, demoActions, demoRewards,
      act, rew]
  have honline_noise_indep : ∀ t : Fin T,
      IndepFun (fun ω ↦ (H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω))
        (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) P := fun t ↦ by
    have := isProbabilityMeasure_trajMeasure K N hK β hlam t.val
    have := isMarkovKernel_actKernel (K := K) (N := N) hK β hlam t.val
    let g_left : StateSpace K N t.val × Fin K →
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin t.val → Fin K × ℝ)) ×
          EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K × Fin K :=
      fun q ↦ (histOfState t.val q.1, q.1.1.1.1, q.1.1.1.2, optArmFn q.1.1.1.1, q.2)
    have hg_meas : Measurable g_left :=
      ((measurable_histOfState t.val).comp measurable_fst).prodMk
        ((measurable_fst.fst.fst.comp measurable_fst).prodMk
          ((measurable_fst.fst.snd.comp measurable_fst).prodMk
            ((hopt_meas.comp (measurable_fst.fst.fst.comp measurable_fst)).prodMk
              measurable_snd)))
    have hpre_m : Measurable (fun ω : Ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
        rew t ω - (θ ω).ofLp (act t ω))) :=
      ((measurable_prefixState t.val T (le_of_lt t.isLt)).prodMk (hact_meas t)).prodMk
        ((hrew_meas t).sub (measurable_euc_apply_action hθ_meas (hact_meas t)))
    have hcomp_eq : (fun ω ↦ (H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω)) =
        (g_left ∘ Prod.fst) ∘ (fun ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
          rew t ω - (θ ω).ofLp (act t ω))) := by
      ext ω : 1
      simp [g_left, hH_eq_pref t, histOfState, prefixState, θ, ϑ, act]
    have hnoise_eq : (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) =
        Prod.snd ∘ (fun ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
          rew t ω - (θ ω).ofLp (act t ω))) := rfl
    have hm1 : Measurable (fun ω ↦ (H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω)) := by
      rw [hcomp_eq]
      exact (hg_meas.comp measurable_fst).comp hpre_m
    have hm2 : Measurable (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) :=
      (hrew_meas t).sub (measurable_euc_apply_action hθ_meas (hact_meas t))
    rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
    have hprod_map :
        P.map (fun ω ↦ ((H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω),
          rew t ω - (θ ω).ofLp (act t ω))) =
        (P.map (fun ω ↦ (H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω))).prod
          (gaussianReal 0 1) := by
      have hmap_l :
          P.map (fun ω ↦ (H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω)) =
          (trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val).map g_left := by
        rw [hcomp_eq, ← Measure.map_map (hg_meas.comp measurable_fst) hpre_m, hstep_unpack t,
          ← Measure.map_map hg_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      have hmap_both :
          P.map (fun ω ↦ ((H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω),
            rew t ω - (θ ω).ofLp (act t ω))) =
          ((trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val).prod
            (gaussianReal 0 1)).map (Prod.map g_left id) := by
        have hcomp_both :
            (fun ω ↦ ((H_fn t ω, θ ω, ϑ ω, optArmFn (θ ω), act t ω),
              rew t ω - (θ ω).ofLp (act t ω))) =
            Prod.map g_left id ∘ (fun ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
              rew t ω - (θ ω).ofLp (act t ω))) := by
          ext ω : 1
          simp [g_left, hH_eq_pref t, histOfState, prefixState, θ, ϑ, act]
        rw [hcomp_both, ← Measure.map_map (hg_meas.prodMap measurable_id) hpre_m, hstep_unpack t]
      rw [hmap_both, hmap_l, ← Measure.map_prod_map _ _ hg_meas measurable_id, Measure.map_id]
    rw [hprod_map, (honline_noise_law t).map_eq]
  have hact_pair_law : ∀ t : Fin T,
      P.map (fun ω ↦ (prefixState t.val T (le_of_lt t.isLt) ω, act t ω)) =
        trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val := fun t ↦ by
    have := isProbabilityMeasure_trajMeasure K N hK β hlam t.val
    have := isMarkovKernel_actKernel (K := K) (N := N) hK β hlam t.val
    have hpre_m : Measurable (fun ω : Ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
        rew t ω - (θ ω).ofLp (act t ω))) :=
      ((measurable_prefixState t.val T (le_of_lt t.isLt)).prodMk (hact_meas t)).prodMk
        ((hrew_meas t).sub (measurable_euc_apply_action hθ_meas (hact_meas t)))
    rw [show (fun ω : Ω ↦ (prefixState t.val T (le_of_lt t.isLt) ω, act t ω)) =
        Prod.fst ∘ (fun ω ↦ ((prefixState t.val T (le_of_lt t.isLt) ω, act t ω),
          rew t ω - (θ ω).ofLp (act t ω))) from rfl,
      ← Measure.map_map measurable_fst hpre_m, hstep_unpack t,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hact_cond_and_cd : ∀ t : Fin T,
      ((fun ω ↦ (θ ω, ϑ ω, optArmFn (θ ω))) ⟂ᵢ[H_fn t,
          measurable_historyWithOffline
            ((Measurable.of_eval hdemo_meas).prodMk (Measurable.of_eval hdemo_rew_meas))
            (fun s ↦ (hact_meas s).prodMk (hrew_meas s)) t.val (le_of_lt t.isLt);
          P] act t) ∧
        condDistrib (act t) (H_fn t) P =ᵐ[P.map (H_fn t)]
          ((itsPosteriorKernel (K := K) (N := N) (k := t.val) β lam).map optArmFn) := by
    intro t
    have := hStdState t.val
    have := isProbabilityMeasure_trajMeasure K N hK β hlam t.val
    have := isMarkovKernel_itsPosteriorKernel (K := K) (N := N) (k := t.val) β hlam
    have : IsMarkovKernel (actKernel (K := K) (N := N) hK β lam t.val) :=
      isMarkovKernel_actKernel hK β hlam t.val
    have hH_meas : Measurable (H_fn t) :=
      measurable_historyWithOffline
        ((Measurable.of_eval hdemo_meas).prodMk (Measurable.of_eval hdemo_rew_meas))
        (fun s ↦ (hact_meas s).prodMk (hrew_meas s)) t.val (le_of_lt t.isLt)
    let postOptKernel := (itsPosteriorKernel (K := K) (N := N) (k := t.val) β lam).map optArmFn
    have hH_map : (trajMeasure K N hK β lam t.val).map (histOfState t.val) = P.map (H_fn t) := by
      rw [hH_eq_pref t, ← Measure.map_map (measurable_histOfState t.val)
        (measurable_prefixState t.val T (le_of_lt t.isLt)),
        trajMeasure_map_prefixState K N hK β hlam (le_of_lt t.isLt)]
    have hpair_m : Measurable (fun ω : Ω ↦ (prefixState t.val T (le_of_lt t.isLt) ω, act t ω)) :=
      (measurable_prefixState t.val T (le_of_lt t.isLt)).prodMk (hact_meas t)
    have hcomp_H : P.map (fun ω ↦ (H_fn t ω, act t ω)) = (P.map (H_fn t)) ⊗ₘ postOptKernel := by
      have hmap_eq : (fun ω ↦ (H_fn t ω, act t ω)) =
          Prod.map (histOfState t.val) id ∘
            (fun ω ↦ (prefixState t.val T (le_of_lt t.isLt) ω, act t ω)) := by
        ext ω : 1
        simp [hH_eq_pref t]
      rw [hmap_eq, ← Measure.map_map ((measurable_histOfState t.val).prodMap measurable_id)
        hpair_m, hact_pair_law t]
      ext s hs
      have hmap_lhs :
          (trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val).map
            (Prod.map (histOfState t.val) id) s =
          (trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val)
            (Prod.map (histOfState t.val) id ⁻¹' s) :=
        Measure.map_apply ((measurable_histOfState t.val).prodMap measurable_id) hs
      rw [hmap_lhs,
        Measure.compProd_apply (hs.preimage ((measurable_histOfState t.val).prodMap measurable_id)),
        Measure.compProd_apply hs, ← hH_map,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_histOfState t.val)]
      refine lintegral_congr fun a ↦ ?_
      simp only [actKernel, Kernel.comap_apply, postOptKernel]
      congr 1
    have hcd_pull : condDistrib (act t) (H_fn t) P =ᵐ[P.map (H_fn t)] postOptKernel :=
      condDistrib_ae_eq_of_measure_eq_compProd hH_meas.aemeasurable (hact_meas t).aemeasurable
        hcomp_H
    let Z : Ω → EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K :=
      fun ω ↦ (θ ω, ϑ ω, optArmFn (θ ω))
    have hZ_meas : Measurable Z :=
      hθ_meas.prodMk (hϑ_meas.prodMk (hopt_meas.comp hθ_meas))
    let fHZ : StateSpace K N t.val →
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin t.val → Fin K × ℝ)) ×
          (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K) :=
      fun s ↦ (histOfState t.val s, (s.1.1.1, s.1.1.2, optArmFn s.1.1.1))
    have hfHZ : Measurable fHZ :=
      (measurable_histOfState t.val).prodMk
        (measurable_fst.fst.fst.prodMk
          (measurable_fst.fst.snd.prodMk (hopt_meas.comp measurable_fst.fst.fst)))
    have hZ_eq_state : (fun ω ↦ ((H_fn t ω, Z ω), act t ω)) =
        (Prod.map fHZ id) ∘
          (fun ω ↦ (prefixState t.val T (le_of_lt t.isLt) ω, act t ω)) := by
      ext ω : 1
      simp [fHZ, Z, hH_eq_pref t, histOfState, prefixState, θ, ϑ]
    have hHZ_eq_state : (fun ω ↦ (H_fn t ω, Z ω)) =
        fHZ ∘ prefixState t.val T (le_of_lt t.isLt) := by
      ext ω : 1
      simp [fHZ, Z, hH_eq_pref t, histOfState, prefixState, θ, ϑ]
    have hcomp_HZ : P.map (fun ω ↦ ((H_fn t ω, Z ω), act t ω)) =
        (P.map (fun ω ↦ (H_fn t ω, Z ω))) ⊗ₘ
          Kernel.prodMkRight (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K)
            postOptKernel := by
      have hmap_HZ : P.map (fun ω ↦ (H_fn t ω, Z ω)) =
          (trajMeasure K N hK β lam t.val).map fHZ := by
        rw [hHZ_eq_state, ← Measure.map_map hfHZ
          (measurable_prefixState t.val T (le_of_lt t.isLt)),
          trajMeasure_map_prefixState K N hK β hlam (le_of_lt t.isLt)]
      rw [hZ_eq_state, ← Measure.map_map (hfHZ.prodMap measurable_id) hpair_m,
        hact_pair_law t, hmap_HZ]
      ext s hs
      have hmap_lhs :
          (trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val).map (Prod.map fHZ id) s =
          (trajMeasure K N hK β lam t.val ⊗ₘ actKernel hK β lam t.val)
            (Prod.map fHZ id ⁻¹' s) :=
        Measure.map_apply (hfHZ.prodMap measurable_id) hs
      rw [hmap_lhs, Measure.compProd_apply (hs.preimage (hfHZ.prodMap measurable_id)),
        Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hfHZ]
      refine lintegral_congr fun a ↦ ?_
      simp only [actKernel, Kernel.comap_apply, Kernel.prodMkRight_apply, postOptKernel]
      congr 1
    have hcd_HZ :
        condDistrib (act t) (fun ω ↦ (H_fn t ω, Z ω)) P =ᵐ[P.map (fun ω ↦ (H_fn t ω, Z ω))]
          Kernel.prodMkRight (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K)
            postOptKernel :=
      condDistrib_ae_eq_of_measure_eq_compProd (hH_meas.prodMk hZ_meas).aemeasurable
        (hact_meas t).aemeasurable hcomp_HZ
    have hqmp : QuasiMeasurePreserving Prod.fst
        (P.map (fun ω ↦ (H_fn t ω, Z ω))) (P.map (H_fn t)) := by
      have hproj : (P.map (fun ω ↦ (H_fn t ω, Z ω))).map Prod.fst = P.map (H_fn t) :=
        Measure.map_map measurable_fst (hH_meas.prodMk hZ_meas)
      exact ⟨measurable_fst.aemeasurable, hproj ▸ Measure.AbsolutelyContinuous.rfl⟩
    have hcd_prod :
        condDistrib (act t) (fun ω ↦ (H_fn t ω, Z ω)) P =ᵐ[P.map (fun ω ↦ (H_fn t ω, Z ω))]
          Kernel.prodMkRight (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K)
            (condDistrib (act t) (H_fn t) P) := by
      filter_upwards [hcd_HZ, hqmp.ae hcd_pull] with p hp1 hp2
      rw [hp1, Kernel.prodMkRight_apply, Kernel.prodMkRight_apply, hp2]
    have hci : Z ⟂ᵢ[H_fn t, hH_meas; P] act t :=
      (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight (hact_meas t) hZ_meas hH_meas).mpr
        hcd_prod
    exact ⟨hci, hcd_pull⟩
  let D : InformedTSDisintegrationData K N T β lam P :=
    { hK := hK
      hlam := hlam
      hΩ_std := hStdΩ
      θ := θ
      hθ_meas := hθ_meas
      ϑ := ϑ
      hϑ_meas := hϑ_meas
      demoActions := demoActions
      hdemo_meas := hdemo_meas
      demoRewards := demoRewards
      hdemo_rew_meas := hdemo_rew_meas
      act := act
      hact_meas := hact_meas
      rew := rew
      hrew_meas := hrew_meas
      hθ_law := hθ_law
      hθ_indep := hθ_indep
      hϑ_diff_indep := hϑ_diff_indep
      hϑ_diff_law := hϑ_diff_law
      hϑ_diff_iIndep := hϑ_diff_iIndep
      hdemo_cond := hdemo_cond
      hdemo_noise_law := hdemo_noise_law
      hdemo_noise_indep := hdemo_noise_indep
      hact_cond_indep := fun t ↦ (hact_cond_and_cd t).1.comp measurable_fst measurable_id
      honline_noise_law := honline_noise_law
      honline_noise_indep := fun t ↦ by
        let proj :
            (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin t.val → Fin K × ℝ)) ×
              EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K × Fin K →
            (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin t.val → Fin K × ℝ)) ×
              EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × Fin K :=
          fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.2)
        have hproj : Measurable proj :=
          measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
        exact (honline_noise_indep t).comp hproj measurable_id }
  have hprob_match : ∀ t : Fin T,
      condDistrib (act t) (H_fn t) P =ᵐ[P.map (H_fn t)]
        condDistrib (fun ω ↦ optArmFn (θ ω)) (H_fn t) P := fun t ↦ by
    have hH_meas : Measurable (H_fn t) :=
      measurable_historyWithOffline
        ((Measurable.of_eval hdemo_meas).prodMk (Measurable.of_eval hdemo_rew_meas))
        (fun s ↦ (hact_meas s).prodMk (hrew_meas s)) t.val (le_of_lt t.isLt)
    have hcd_θ :=
      condDistrib_theta_history_ae_eq_itsPosteriorKernel_of_data D t.val (le_of_lt t.isLt)
    change condDistrib θ (H_fn t) P =ᵐ[P.map (H_fn t)]
      itsPosteriorKernel (K := K) (N := N) (k := t.val) β lam at hcd_θ
    have hcd_opt := condDistrib_comp hH_meas.aemeasurable hθ_meas.aemeasurable hopt_meas (μ := P)
    filter_upwards [(hact_cond_and_cd t).2, hcd_θ, hcd_opt] with h h1 h2 h3
    rw [h1, Kernel.map_apply _ hopt_meas, ← h2, ← Kernel.map_apply _ hopt_meas]
    exact h3.symm
  exact ⟨Ω, instM, P, inferInstance, ⟨{
    hK := hK
    hlam := hlam
    hΩ_std := hStdΩ
    θ := θ
    hθ_meas := hθ_meas
    ϑ := ϑ
    hϑ_meas := hϑ_meas
    optArmFn := optArmFn
    hopt_meas := hopt_meas
    hopt := fun ω a ↦ argmaxArm_optimal hK (θ ω) a
    demoActions := demoActions
    hdemo_meas := hdemo_meas
    demoRewards := demoRewards
    hdemo_rew_meas := hdemo_rew_meas
    act := act
    hact_meas := hact_meas
    rew := rew
    hrew_meas := hrew_meas
    hθ_law := hθ_law
    hθ_indep := hθ_indep
    hϑ_diff_indep := hϑ_diff_indep
    hϑ_diff_law := hϑ_diff_law
    hϑ_diff_iIndep := hϑ_diff_iIndep
    hdemo_cond := hdemo_cond
    hdemo_noise_law := hdemo_noise_law
    hdemo_noise_indep := hdemo_noise_indep
    hact_cond_indep := fun t ↦ (hact_cond_and_cd t).1
    hprob_match := hprob_match
    honline_noise_law := honline_noise_law
    honline_noise_indep := honline_noise_indep }⟩⟩

end NonVacuityConstruction

end Papers.arxiv_2302_03319
