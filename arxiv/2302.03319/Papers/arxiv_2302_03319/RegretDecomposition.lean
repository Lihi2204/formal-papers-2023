module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v1), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.Setting
public import Papers.arxiv_2302_03319.ContinuousMutualInfo
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Informative Sets, Information-Theoretic Regret Decomposition, and Main General Bound

Formalizes Section 4.2 (`theory.tex`) and Appendices A–B (`appendix.tex`) of Botao Hao, Rahul
Jain, Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve Online
Learning: Quality Matters"* (`arXiv:2302.03319v1`) on top of the canonical stochastic bandit
model `ThompsonSamplingBandit` and standard Borel conditional mutual information.
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

section InformativeSet

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- Definition 4.1 (`theory.tex`, Eq. `def:informative_set`): a random subset
$\mathcal{U}(\omega) \subseteq \mathcal{A}$ is $(1-\varepsilon)$-informative with respect to the
optimal action $A^*$ under measure $P$ if $0 \le \varepsilon \le 1$ and
$\mathbb{P}(A^* \in \mathcal{U}) \ge 1 - \varepsilon$. -/
@[expose] def IsInformativeSet (U : Ω → Finset A) (optimalArm : Ω → A) (P : Measure Ω)
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε ≤ 1 ∧ 1 - ε ≤ P.real {ω | optimalArm ω ∈ U ω}

lemma isInformativeSet_iff (U : Ω → Finset A) (optimalArm : Ω → A) (P : Measure Ω) (ε : ℝ) :
    IsInformativeSet U optimalArm P ε ↔
      0 ≤ ε ∧ ε ≤ 1 ∧ 1 - ε ≤ P.real {ω | optimalArm ω ∈ U ω} :=
  Iff.rfl

/-- The full action set $\mathcal{A}$ is $(1-\varepsilon)$-informative for every
$\varepsilon \in [0, 1]$ (`theory.tex`, Section 4.2). -/
theorem isInformativeSet_univ [Fintype A] (optimalArm : Ω → A) (P : Measure Ω)
    [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsInformativeSet (fun _ ↦ (Finset.univ : Finset A)) optimalArm P ε := by
  refine ⟨hε0, hε1, ?_⟩
  have huniv : {ω : Ω | optimalArm ω ∈ (Finset.univ : Finset A)} = Set.univ := by
    ext ω; simp
  rw [huniv, probReal_univ]
  linarith

/-- Failure probability bound: if $\mathcal{U}$ is $(1-\varepsilon)$-informative, then
$\mathbb{P}(A^* \notin \mathcal{U}) \le \varepsilon$. -/
theorem not_mem_informativeSet_measureReal_le {U : Ω → Finset A} {optimalArm : Ω → A}
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
    (hmeas : MeasurableSet {ω | optimalArm ω ∈ U ω})
    (h : IsInformativeSet U optimalArm P ε) :
    P.real {ω | optimalArm ω ∉ U ω} ≤ ε := by
  have hunion : P.real {ω | optimalArm ω ∈ U ω} + P.real {ω | optimalArm ω ∈ U ω}ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmeas.compl, Set.union_compl_self, probReal_univ]
  change P.real {ω | optimalArm ω ∈ U ω}ᶜ ≤ ε
  linarith [h.2.2]

/-- Expected cardinality lower bound: a $(1-\varepsilon)$-informative set satisfies
$\mathbb{E}[|\mathcal{U}|] \ge 1 - \varepsilon$. -/
theorem expected_card_informativeSet_ge {U : Ω → Finset A} {optimalArm : Ω → A}
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
    (hmeas : MeasurableSet {ω | optimalArm ω ∈ U ω})
    (hint : Integrable (fun ω ↦ ((U ω).card : ℝ)) P)
    (h : IsInformativeSet U optimalArm P ε) :
    1 - ε ≤ ∫ ω, ((U ω).card : ℝ) ∂P := by
  set s := {ω | optimalArm ω ∈ U ω}
  have hind_int : Integrable (s.indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have hle : ∀ ω, s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ≤ ((U ω).card : ℝ) := fun ω ↦ by
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω]
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨optimalArm ω, hω⟩)
    · simp only [Set.indicator_of_notMem hω]
      exact Nat.cast_nonneg _
  have hint_eval : ∫ ω, s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P = P.real s := by
    rw [integral_indicator hmeas, integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ, Measure.real]
  calc 1 - ε ≤ P.real s := h.2.2
    _ = ∫ ω, s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P := hint_eval.symm
    _ ≤ ∫ ω, ((U ω).card : ℝ) ∂P := integral_mono hind_int hint hle

end InformativeSet

section BanditModel

/-- Canonical probabilistic model for Thompson Sampling on a stochastic $K$-armed linear bandit
(`setting.tex` and `theory.tex`), bundling parameter prior, optimal arm, offline dataset, online
actions and rewards, conditional independence of $(θ, A^*)$ and $A_t$ given history $\mathcal{D}_t$,
probability matching, independent zero-mean $v_\eta$-sub-Gaussian reward noise, and
$v_\theta$-sub-Gaussian posterior mean rewards. -/
structure ThompsonSamplingBandit (Ω D0 A : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace A] {d : ℕ} (T : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (armVec : A → EuclideanSpace ℝ (Fin d)) where
  /-- Unknown parameter vector $\theta \in \mathbb{R}^d$. -/
  θ : Ω → EuclideanSpace ℝ (Fin d)
  /-- Optimal arm $A^* \in \arg\max_{a \in \mathcal{A}} \langle a, \theta \rangle$. -/
  optimalArm : Ω → A
  /-- Offline demonstration dataset $\mathcal{D}_0$. -/
  D₀ : Ω → D0
  /-- Online action $A_t$ selected by Thompson Sampling at round $t$. -/
  act : Fin T → Ω → A
  /-- Online reward $R_t$ observed at round $t$. -/
  rew : Fin T → Ω → ℝ
  /-- Sub-Gaussian variance proxy $v_\theta$ of posterior mean rewards. -/
  vθ : ℝ≥0
  /-- Sub-Gaussian variance proxy $v_\eta$ of online reward noise. -/
  vη : ℝ≥0
  hv_pos : 0 < (vθ : ℝ) + (vη : ℝ)
  hθ_meas : Measurable θ
  hθ_int : Integrable (fun ω ↦ ‖θ ω‖) P
  hopt_meas : Measurable optimalArm
  hopt : IsOptimalArm armVec θ optimalArm
  hD₀_meas : Measurable D₀
  hact_meas : ∀ t : Fin T, Measurable (act t)
  hrew_meas : ∀ t : Fin T, Measurable (rew t)
  hrew_int : ∀ t : Fin T, Integrable (rew t) P
  hcond_indep : ∀ t : Fin T,
    (fun ω ↦ (θ ω, optimalArm ω)) ⟂ᵢ[
      historyWithOffline D₀ (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt),
      measurable_historyWithOffline hD₀_meas
        (fun s ↦ (hact_meas s).prodMk (hrew_meas s)) t.val (le_of_lt t.isLt); P]
      (act t)
  hprob_match : ∀ t : Fin T,
    condDistrib (act t)
      (historyWithOffline D₀ (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt)) P =ᵐ[
        P.map (historyWithOffline D₀ (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt))]
      condDistrib optimalArm
        (historyWithOffline D₀ (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt)) P
  hnoise_indep : ∀ t : Fin T,
    IndepFun
      (fun ω ↦ (historyWithOffline D₀ (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt) ω,
        θ ω, optimalArm ω, act t ω))
      (fun ω ↦ rew t ω - actionMeanReward armVec (θ ω) (act t ω)) P
  hnoise_mean : ∀ t : Fin T,
    ∫ ω, (rew t ω - actionMeanReward armVec (θ ω) (act t ω)) ∂P = 0
  hnoise_subg : ∀ t : Fin T,
    HasSubgaussianMGF (fun ω ↦ rew t ω - actionMeanReward armVec (θ ω) (act t ω)) vη P
  hpost_subg : ∀ t : Fin T,
    ∀ᵐ h ∂(P.map
        (historyWithOffline D₀ (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt))),
      ∀ a : A,
        let π := condDistrib θ
          (historyWithOffline D₀ (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt)) P h
        HasSubgaussianMGF
          (fun x ↦ actionMeanReward armVec x a - ∫ y, actionMeanReward armVec y a ∂π) vθ π

namespace ThompsonSamplingBandit

variable {Ω D0 A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {armVec : A → EuclideanSpace ℝ (Fin d)}

/-- Online observation pair $(A_t, R_t)$ at round $t$. -/
def obs (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) (ω : Ω) : A × ℝ :=
  (B.act t ω, B.rew t ω)

theorem obs_def (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) (ω : Ω) :
    B.obs t ω = (B.act t ω, B.rew t ω) :=
  (rfl)

@[fun_prop]
theorem measurable_obs (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) :
    Measurable (B.obs t) :=
  (B.hact_meas t).prodMk (B.hrew_meas t)

/-- Dataset $\mathcal{D}_t = (\mathcal{D}_0, \{(A_s, R_s)\}_{s < t})$ available before round $t$. -/
def history (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) (ω : Ω) :
    D0 × (Fin t.val → A × ℝ) :=
  historyWithOffline B.D₀ B.obs t.val (le_of_lt t.isLt) ω

theorem history_def (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) :
    B.history t =
      historyWithOffline B.D₀ (fun s ω ↦ (B.act s ω, B.rew s ω)) t.val (le_of_lt t.isLt) :=
  (rfl)

@[fun_prop]
theorem measurable_history (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) :
    Measurable (B.history t) :=
  measurable_historyWithOffline B.hD₀_meas B.measurable_obs t.val (le_of_lt t.isLt)

/-- Reward noise $\eta_t = R_t - \langle A_t, \theta \rangle$ at round $t$. -/
noncomputable def noise (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) (ω : Ω) : ℝ :=
  B.rew t ω - actionMeanReward armVec (B.θ ω) (B.act t ω)

theorem noise_def (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) (ω : Ω) :
    B.noise t ω = B.rew t ω - actionMeanReward armVec (B.θ ω) (B.act t ω) :=
  (rfl)

/-- Combined variance proxy $v = v_\theta + v_\eta$. -/
def totalVarProxy (B : ThompsonSamplingBandit Ω D0 A T P armVec) : ℝ≥0 :=
  B.vθ + B.vη

theorem totalVarProxy_def (B : ThompsonSamplingBandit Ω D0 A T P armVec) :
    B.totalVarProxy = B.vθ + B.vη :=
  (rfl)

theorem totalVarProxy_pos (B : ThompsonSamplingBandit Ω D0 A T P armVec) :
    0 < (B.totalVarProxy : ℝ) := by
  rw [totalVarProxy_def]
  exact B.hv_pos

/-- Regular conditional joint distribution of $(\theta, A^*, A_t, R_t)$ given $\mathcal{D}_t$. -/
noncomputable def postJoint (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T)
    (h : D0 × (Fin t.val → A × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ) :=
  condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω)) (B.history t) P h

theorem postJoint_def (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T)
    (h : D0 × (Fin t.val → A × ℝ)) :
    B.postJoint t h =
      condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω)) (B.history t) P h :=
  (rfl)

/-- Regular conditional distribution of $(\theta, A^*, A_t)$ given $\mathcal{D}_t$. -/
noncomputable def postBase (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T)
    (h : D0 × (Fin t.val → A × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d) × A × A) :=
  condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P h

theorem postBase_def (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T)
    (h : D0 × (Fin t.val → A × ℝ)) :
    B.postBase t h =
      condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P h :=
  (rfl)

end ThompsonSamplingBandit

/-- Top-level helper alias for `ThompsonSamplingBandit.history`. -/
abbrev banditHistory {Ω D0 A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {armVec : A → EuclideanSpace ℝ (Fin d)} (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) (ω : Ω) : D0 × (Fin t.val → A × ℝ) :=
  B.history t ω

end BanditModel

section MeasurabilityAndIntegrabilityHelpers

private lemma measurable_actionMeanReward_pair {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {d : ℕ} (armVec : A → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × A ↦ actionMeanReward armVec p.1 p.2) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × A ↦ actionMeanReward armVec p.1 p.2) =
      fun p ↦ ∑ a : A, if p.2 = a then actionMeanReward armVec p.1 a else 0 := by
    ext p; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  refine Measurable.ite (measurable_snd (measurableSet_singleton a)) ?_ measurable_const
  exact (continuous_const.inner continuous_id).measurable.comp measurable_fst

private lemma abs_actionMeanReward_le {A : Type*} [Fintype A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (a : A) :
    |actionMeanReward armVec θ a| ≤ (∑ b : A, ‖armVec b‖) * ‖θ‖ := by
  rw [actionMeanReward_def]
  calc |inner ℝ (armVec a) θ|
      ≤ ‖armVec a‖ * ‖θ‖ := abs_real_inner_le_norm (armVec a) θ
    _ ≤ (∑ b : A, ‖armVec b‖) * ‖θ‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun b _ ↦ norm_nonneg (armVec b)) (Finset.mem_univ a))
          (norm_nonneg θ)

private lemma continuous_sup_actionMeanReward {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a)) := by
  classical
  have hcont : ∀ (s : Finset A) (hs : s.Nonempty),
      Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
        s.sup' hs (fun a ↦ actionMeanReward armVec θ a)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa [actionMeanReward_def] using (continuous_const.inner continuous_id)
    | @cons a s ha hs ih =>
      have heq : (fun θ : EuclideanSpace ℝ (Fin d) ↦
          (s.cons a ha).sup' ⟨a, Finset.mem_cons_self a s⟩
            (fun b ↦ actionMeanReward armVec θ b)) =
          fun θ ↦ max (actionMeanReward armVec θ a)
            (s.sup' hs (fun b ↦ actionMeanReward armVec θ b)) := by
        ext θ; exact Finset.sup'_cons hs (fun b ↦ actionMeanReward armVec θ b)
      rw [heq]
      exact (continuous_const.inner continuous_id).max ih
  exact hcont Finset.univ Finset.univ_nonempty

private lemma continuous_inf_actionMeanReward {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a)) := by
  classical
  have hcont : ∀ (s : Finset A) (hs : s.Nonempty),
      Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
        s.inf' hs (fun a ↦ actionMeanReward armVec θ a)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa [actionMeanReward_def] using (continuous_const.inner continuous_id)
    | @cons a s ha hs ih =>
      have heq : (fun θ : EuclideanSpace ℝ (Fin d) ↦
          (s.cons a ha).inf' ⟨a, Finset.mem_cons_self a s⟩
            (fun b ↦ actionMeanReward armVec θ b)) =
          fun θ ↦ min (actionMeanReward armVec θ a)
            (s.inf' hs (fun b ↦ actionMeanReward armVec θ b)) := by
        ext θ; exact Finset.inf'_cons hs (fun b ↦ actionMeanReward armVec θ b)
      rw [heq]
      exact (continuous_const.inner continuous_id).min ih
  exact hcont Finset.univ Finset.univ_nonempty

private lemma abs_sup_actionMeanReward_le {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    |Finset.univ.sup' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a)| ≤
      (∑ b : A, ‖armVec b‖) * ‖θ‖ := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ actionMeanReward armVec θ a)
  rw [ha₀]
  exact abs_actionMeanReward_le armVec θ a₀

private lemma abs_inf_actionMeanReward_le {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    |Finset.univ.inf' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a)| ≤
      (∑ b : A, ‖armVec b‖) * ‖θ‖ := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ actionMeanReward armVec θ a)
  rw [ha₀]
  exact abs_actionMeanReward_le armVec θ a₀

private lemma integrable_actionMeanReward_of_norm {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {d : ℕ} {armVec : A → EuclideanSpace ℝ (Fin d)} {μ : Measure Ω}
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθm : Measurable θ)
    (hθint : Integrable (fun ω ↦ ‖θ ω‖) μ) {arm : Ω → A} (harm : Measurable arm) :
    Integrable (fun ω ↦ actionMeanReward armVec (θ ω) (arm ω)) μ := by
  let _ : Fintype A := Fintype.ofFinite A
  refine Integrable.mono' (hθint.const_mul (∑ b : A, ‖armVec b‖)) ?_ ?_
  · exact ((measurable_actionMeanReward_pair armVec).comp (hθm.prodMk harm)).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact abs_actionMeanReward_le armVec (θ ω) (arm ω)

private lemma integrable_sup_actionMeanReward_of_norm {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] {d : ℕ} {armVec : A → EuclideanSpace ℝ (Fin d)} {μ : Measure Ω}
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθm : Measurable θ)
    (hθint : Integrable (fun ω ↦ ‖θ ω‖) μ) :
    Integrable (fun ω ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec (θ ω) a)) μ := by
  refine Integrable.mono' (hθint.const_mul (∑ b : A, ‖armVec b‖)) ?_ ?_
  · exact ((continuous_sup_actionMeanReward armVec).measurable.comp hθm).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact abs_sup_actionMeanReward_le armVec (θ ω)

private lemma integrable_inf_actionMeanReward_of_norm {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] {d : ℕ} {armVec : A → EuclideanSpace ℝ (Fin d)} {μ : Measure Ω}
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθm : Measurable θ)
    (hθint : Integrable (fun ω ↦ ‖θ ω‖) μ) :
    Integrable (fun ω ↦
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec (θ ω) a)) μ := by
  refine Integrable.mono' (hθint.const_mul (∑ b : A, ‖armVec b‖)) ?_ ?_
  · exact ((continuous_inf_actionMeanReward armVec).measurable.comp hθm).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact abs_inf_actionMeanReward_le armVec (θ ω)

private lemma ThompsonSamplingBandit.measurable_noise {Ω D0 A : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {armVec : A → EuclideanSpace ℝ (Fin d)} (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) :
    Measurable (B.noise t) := by
  rw [show B.noise t =
      fun ω ↦ B.rew t ω - actionMeanReward armVec (B.θ ω) (B.act t ω) from
    funext (B.noise_def t)]
  exact (B.hrew_meas t).sub
    ((measurable_actionMeanReward_pair armVec).comp (B.hθ_meas.prodMk (B.hact_meas t)))

end MeasurabilityAndIntegrabilityHelpers

section PosteriorDisintegrationAndInfoRatio

variable {Ω D0 A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {armVec : A → EuclideanSpace ℝ (Fin d)}

private lemma compProd_prod_map_assoc {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (ν : Measure γ) [IsProbabilityMeasure ν] :
    ((μ ⊗ₘ κ).prod ν).map (fun p : (α × β) × γ ↦ (p.1.1, (p.1.2, p.2))) =
      μ ⊗ₘ (κ ×ₖ Kernel.const α ν) := by
  let g : (α × β) × γ → α × (β × γ) := fun p ↦ (p.1.1, (p.1.2, p.2))
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  ext S hS
  rw [Measure.map_apply hg hS, Measure.prod_apply (hg hS),
    Measure.lintegral_compProd (measurable_measure_prodMk_left (hg hS)),
    Measure.compProd_apply hS]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_apply (measurable_prodMk_left hS)]
  rfl

/-- Conditional joint posterior disintegration (`postJoint_eq_map_noise_prod`): for
$(P_{\mathcal{D}_t})$-almost every history $h$, the conditional joint law of
$(\theta, A^*, A_t, R_t)$ given $\mathcal{D}_t = h$ equals the pushforward of
$\mathrm{postBase}(h) \otimes \mathcal{L}(\eta_t)$ under
$((\theta, a^*, a), \eta) \mapsto (\theta, a^*, a, \langle a, \theta \rangle + \eta)$. -/
theorem postJoint_eq_map_noise_prod (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) :
    ∀ᵐ h ∂(P.map (B.history t)),
      B.postJoint t h =
        ((B.postBase t h).prod (P.map (B.noise t))).map
          (fun p : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ ↦
            (p.1.1, p.1.2.1, p.1.2.2, actionMeanReward armVec p.1.1 p.1.2.2 + p.2)) := by
  let f : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ →
      EuclideanSpace ℝ (Fin d) × A × A × ℝ :=
    fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, actionMeanReward armVec p.1.1 p.1.2.2 + p.2)
  have hf : Measurable f :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (((measurable_actionMeanReward_pair armVec).comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst)))).add
            measurable_snd)))
  let Z1 : Ω → (D0 × (Fin t.val → A × ℝ)) × (EuclideanSpace ℝ (Fin d) × A × A) :=
    fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω))
  have hZ1 : Measurable Z1 :=
    (B.measurable_history t).prodMk (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t)))
  have hindep : IndepFun Z1 (B.noise t) P := by
    let φ : (D0 × (Fin t.val → A × ℝ)) × EuclideanSpace ℝ (Fin d) × A × A →
        (D0 × (Fin t.val → A × ℝ)) × EuclideanSpace ℝ (Fin d) × A × A :=
      fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2)
    have hφ : Measurable φ :=
      measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hZ1_eq : Z1 = φ ∘ fun ω ↦ (B.history t ω, B.θ ω, B.optimalArm ω, B.act t ω) := rfl
    have hη_eq : B.noise t =
        fun ω ↦ B.rew t ω - actionMeanReward armVec (B.θ ω) (B.act t ω) :=
      funext (B.noise_def t)
    rw [hZ1_eq, hη_eq]
    exact (B.hnoise_indep t).comp hφ measurable_id
  have hmap_prod : P.map (fun ω ↦ (Z1 ω, B.noise t ω)) =
      (P.map Z1).prod (P.map (B.noise t)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ1.aemeasurable
      (B.measurable_noise t).aemeasurable).1 hindep
  let κBase : Kernel (D0 × (Fin t.val → A × ℝ)) (EuclideanSpace ℝ (Fin d) × A × A) :=
    condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P
  have hZ1_compProd : P.map Z1 = (P.map (B.history t)) ⊗ₘ κBase :=
    (compProd_map_condDistrib (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable).symm
  let g : ((D0 × (Fin t.val → A × ℝ)) × (EuclideanSpace ℝ (Fin d) × A × A)) × ℝ →
      (D0 × (Fin t.val → A × ℝ)) × ((EuclideanSpace ℝ (Fin d) × A × A) × ℝ) :=
    fun p ↦ (p.1.1, (p.1.2, p.2))
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hLHS : P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω))) =
      ((P.map (fun ω ↦ (Z1 ω, B.noise t ω))).map g).map (Prod.map id f) := by
    rw [Measure.map_map (measurable_id.prodMap hf) hg,
      Measure.map_map ((measurable_id.prodMap hf).comp hg)
        (hZ1.prodMk (B.measurable_noise t))]
    congr 1
    ext ω <;> simp [Z1, g, f, ThompsonSamplingBandit.noise_def]
  have hRHS : P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω))) =
      (P.map (B.history t)) ⊗ₘ ((κBase ×ₖ Kernel.const _ (P.map (B.noise t))).map f) := by
    rw [hLHS, hmap_prod, hZ1_compProd, compProd_prod_map_assoc, Measure.compProd_map hf]
  have hcd : condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω))
      (B.history t) P =ᵐ[P.map (B.history t)]
      (κBase ×ₖ Kernel.const _ (P.map (B.noise t))).map f :=
    condDistrib_ae_eq_of_measure_eq_compProd (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk ((B.hact_meas t).prodMk (B.hrew_meas t)))).aemeasurable
      hRHS
  filter_upwards [hcd] with h hh
  rw [B.postJoint_def, B.postBase_def, hh, Kernel.map_apply _ hf, Kernel.prod_apply,
    Kernel.const_apply]

private lemma postBase_indep_ae (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) :
    ∀ᵐ h ∂(P.map (B.history t)),
      IndepFun (fun q ↦ (q.1, q.2.1)) (fun q ↦ q.2.2) (B.postBase t h) ∧
      (B.postBase t h).map (fun q ↦ q.2.2) = (B.postBase t h).map (fun q ↦ q.2.1) ∧
      (B.postBase t h).map Prod.fst = condDistrib B.θ (B.history t) P h := by
  let κ1 := condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω)) (B.history t) P
  let κ2 := condDistrib (B.act t) (B.history t) P
  let e : (EuclideanSpace ℝ (Fin d) × A) × A ≃ᵐ EuclideanSpace ℝ (Fin d) × A × A :=
    MeasurableEquiv.prodAssoc
  have hcond : P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω), B.act t ω)) =
      (P.map (B.history t)) ⊗ₘ (κ1 ×ₖ κ2) := by
    rw [Measure.compProd_eq_comp_prod]
    exact (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      (B.hθ_meas.prodMk B.hopt_meas) (B.hact_meas t) (B.measurable_history t)).1
      (B.hcond_indep t)
  have hcomp : P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω))) =
      (P.map (B.history t)) ⊗ₘ ((κ1 ×ₖ κ2).map e) := by
    have hmap : P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω))) =
        (P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω), B.act t ω))).map
          (Prod.map id e) := by
      rw [Measure.map_map (measurable_id.prodMap e.measurable)
        ((B.measurable_history t).prodMk ((B.hθ_meas.prodMk B.hopt_meas).prodMk
          (B.hact_meas t)))]
      rfl
    rw [hmap, hcond, Measure.compProd_map e.measurable]
  have hbase_eq : condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P
      =ᵐ[P.map (B.history t)] (κ1 ×ₖ κ2).map e :=
    condDistrib_ae_eq_of_measure_eq_compProd (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable hcomp
  have hm_act : (condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P).map
      (fun q ↦ q.2.2) =ᵐ[P.map (B.history t)]
      condDistrib (B.act t) (B.history t) P :=
    (condDistrib_comp (μ := P) (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable
      (measurable_snd.comp measurable_snd)).symm
  have hm_opt : (condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P).map
      (fun q ↦ q.2.1) =ᵐ[P.map (B.history t)]
      condDistrib B.optimalArm (B.history t) P :=
    (condDistrib_comp (μ := P) (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable
      (measurable_fst.comp measurable_snd)).symm
  have hm_θ : (condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P).map
      Prod.fst =ᵐ[P.map (B.history t)]
      condDistrib B.θ (B.history t) P :=
    (condDistrib_comp (μ := P) (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable measurable_fst).symm
  filter_upwards [hbase_eq, hm_act, hm_opt, hm_θ, B.hprob_match t] with
    h hbase hact hopt hθ hmatch
  have _ : IsProbabilityMeasure (B.postBase t h) := by
    rw [B.postBase_def]
    infer_instance
  have hmap_e : B.postBase t h = ((κ1 h).prod (κ2 h)).map e := by
    rw [B.postBase_def, hbase, Kernel.map_apply _ e.measurable, Kernel.prod_apply]
  have hprod_eq : (B.postBase t h).map (fun q ↦ ((q.1, q.2.1), q.2.2)) =
      ((B.postBase t h).map (fun q ↦ (q.1, q.2.1))).prod
        ((B.postBase t h).map (fun q ↦ q.2.2)) := by
    have hlhs : (B.postBase t h).map (fun q ↦ ((q.1, q.2.1), q.2.2)) = (κ1 h).prod (κ2 h) := by
      have hm := Measure.map_map e.symm.measurable e.measurable (μ := (κ1 h).prod (κ2 h))
      rw [hmap_e]
      exact hm.trans (by simp)
    have h1 : (B.postBase t h).map (fun q ↦ (q.1, q.2.1)) = κ1 h := by
      have hm1 := Measure.map_map (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        e.measurable (μ := (κ1 h).prod (κ2 h))
      rw [hmap_e]
      refine hm1.trans ?_
      change ((κ1 h).prod (κ2 h)).map Prod.fst = κ1 h
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h2 : (B.postBase t h).map (fun q ↦ q.2.2) = κ2 h := by
      have hm2 := Measure.map_map (measurable_snd.comp measurable_snd)
        e.measurable (μ := (κ1 h).prod (κ2 h))
      rw [hmap_e]
      refine hm2.trans ?_
      change ((κ1 h).prod (κ2 h)).map Prod.snd = κ2 h
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [hlhs, h1, h2]
  have hind : IndepFun (fun q ↦ (q.1, q.2.1)) (fun q ↦ q.2.2) (B.postBase t h) :=
    (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable).2 hprod_eq
  have hm_eq : (B.postBase t h).map (fun q ↦ q.2.2) = (B.postBase t h).map (fun q ↦ q.2.1) := by
    have hka : ((condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P).map
        (fun q ↦ q.2.2)) h =
        ((condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P) h).map
          (fun q ↦ q.2.2) :=
      Kernel.map_apply _ (measurable_snd.comp measurable_snd) h
    have hko : ((condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P).map
        (fun q ↦ q.2.1)) h =
        ((condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P) h).map
          (fun q ↦ q.2.1) :=
      Kernel.map_apply _ (measurable_fst.comp measurable_snd) h
    rw [B.postBase_def, ← hka, ← hko]
    exact hact.trans (hmatch.trans hopt.symm)
  have hθ_eq : (B.postBase t h).map Prod.fst = condDistrib B.θ (B.history t) P h := by
    rw [B.postBase_def, ← Kernel.map_apply _ measurable_fst]
    exact hθ
  exact ⟨hind, hm_eq, hθ_eq⟩

private lemma postJoint_integrable_ae (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) :
    ∀ᵐ h ∂(P.map (B.history t)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × A × A × ℝ ↦ p.2.2.2) (B.postJoint t h) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × A × A × ℝ ↦ ‖p.1‖) (B.postJoint t h) ∧
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × A × A ↦ ‖q.1‖) (B.postBase t h) := by
  have h1 : ∀ᵐ h ∂(P.map (B.history t)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × A × A × ℝ ↦ p.2.2.2)
        (B.postJoint t h) := by
    have hf : Integrable (fun z : (D0 × (Fin t.val → A × ℝ)) ×
        (EuclideanSpace ℝ (Fin d) × A × A × ℝ) ↦ z.2.2.2.2)
        (P.map fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω))) :=
      (integrable_map_measure
        (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable
        ((B.measurable_history t).prodMk
          (B.hθ_meas.prodMk
            (B.hopt_meas.prodMk ((B.hact_meas t).prodMk (B.hrew_meas t))))).aemeasurable).mpr
        (B.hrew_int t)
    have hcd := hf.condDistrib_ae_map (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk
        (B.hopt_meas.prodMk ((B.hact_meas t).prodMk (B.hrew_meas t)))).aemeasurable
    filter_upwards [hcd] with h hh
    rw [B.postJoint_def]
    exact hh
  have h2 : ∀ᵐ h ∂(P.map (B.history t)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × A × A × ℝ ↦ ‖p.1‖) (B.postJoint t h) := by
    have hf : Integrable (fun z : (D0 × (Fin t.val → A × ℝ)) ×
        (EuclideanSpace ℝ (Fin d) × A × A × ℝ) ↦ ‖z.2.1‖)
        (P.map fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω))) :=
      (integrable_map_measure
        (continuous_norm.measurable.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
        ((B.measurable_history t).prodMk
          (B.hθ_meas.prodMk
            (B.hopt_meas.prodMk ((B.hact_meas t).prodMk (B.hrew_meas t))))).aemeasurable).mpr
        B.hθ_int
    have hcd := hf.condDistrib_ae_map (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk
        (B.hopt_meas.prodMk ((B.hact_meas t).prodMk (B.hrew_meas t)))).aemeasurable
    filter_upwards [hcd] with h hh
    rw [B.postJoint_def]
    exact hh
  have h3 : ∀ᵐ h ∂(P.map (B.history t)),
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × A × A ↦ ‖q.1‖) (B.postBase t h) := by
    have hf : Integrable (fun z : (D0 × (Fin t.val → A × ℝ)) ×
        (EuclideanSpace ℝ (Fin d) × A × A) ↦ ‖z.2.1‖)
        (P.map fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω))) :=
      (integrable_map_measure
        (continuous_norm.measurable.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
        ((B.measurable_history t).prodMk
          (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t)))).aemeasurable).mpr
        B.hθ_int
    have hcd := hf.condDistrib_ae_map (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable
    filter_upwards [hcd] with h hh
    rw [B.postBase_def]
    exact hh
  filter_upwards [h1, h2, h3] with h h1h h2h h3h
  exact ⟨h1h, h2h, h3h⟩

private lemma measurable_actionMeanReward_arm {d : ℕ} {A : Type*}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ actionMeanReward armVec θ a) :=
  Continuous.measurable (continuous_const.inner continuous_id)

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] Prod.snd := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hinter : (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (α × β)) = s ×ˢ t := by
    ext ⟨x, y⟩; simp
  have h1 : (Prod.fst ⁻¹' s : Set (α × β)) = s ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  have h2 : (Prod.snd ⁻¹' t : Set (α × β)) = Set.univ ×ˢ t := by ext ⟨x, y⟩; simp
  rw [hinter, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp [measure_univ]

private lemma cond_prod_fst_eq_of_indepFun {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → β} {Y : α → γ} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ) (a : γ)
    (ha : μ {q | Y q = a} ≠ 0) :
    (μ[| {q | Y q = a}]).map X = μ.map X := by
  ext s hs
  have hca := cond_apply (hY (measurableSet_singleton a)) (X ⁻¹' s) (μ := μ)
  rw [Measure.map_apply hX hs, Measure.map_apply hX hs]
  change μ[X ⁻¹' s | Y ⁻¹' {a}] = μ (X ⁻¹' s)
  rw [hca]
  have hinter : μ (Y ⁻¹' {a} ∩ X ⁻¹' s) = μ (X ⁻¹' s) * μ (Y ⁻¹' {a}) := by
    rw [Set.inter_comm]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.1 hind) s {a} hs (measurableSet_singleton a)
  have ha' : μ (Y ⁻¹' {a}) ≠ 0 := ha
  rw [hinter, mul_comm (μ (X ⁻¹' s)), ← mul_assoc, ENNReal.inv_mul_cancel ha' (measure_ne_top μ _),
    one_mul]

omit [Fintype A] [Nonempty A] [StandardBorelSpace A] in
private lemma cond_setIntegral_noise_reduce {d : ℕ} [Finite A]
    (armVec : A → EuclideanSpace ℝ (Fin d))
    {β : Measure (EuclideanSpace ℝ (Fin d) × A × A)} [IsProbabilityMeasure β]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_int : Integrable id ν) (hν_mean : ∫ y, y ∂ν = 0)
    (hβ_norm : Integrable (fun q : EuclideanSpace ℝ (Fin d) × A × A ↦ ‖q.1‖) β)
    (S : Set (EuclideanSpace ℝ (Fin d) × A × A)) (_hS : MeasurableSet S) :
    ∫ (p : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ) in S ×ˢ Set.univ,
      (actionMeanReward armVec p.1.1 p.1.2.2 + p.2) ∂(β.prod ν) =
      ∫ q in S, actionMeanReward armVec q.1 q.2.2 ∂β := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hf_int : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ ↦
      actionMeanReward armVec p.1.1 p.1.2.2 + p.2) ((β.restrict S).prod ν) := by
    have h1 : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ ↦
        actionMeanReward armVec p.1.1 p.1.2.2) ((β.restrict S).prod ν) :=
      (integrable_actionMeanReward_of_norm measurable_fst (hβ_norm.restrict)
        (measurable_snd.comp measurable_snd)).comp_fst ν
    have h2 : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ ↦ p.2)
        ((β.restrict S).prod ν) :=
      hν_int.comp_snd (β.restrict S)
    exact h1.add h2
  rw [integral_prod _ hf_int]
  have hinner : ∀ q : EuclideanSpace ℝ (Fin d) × A × A,
      ∫ η : ℝ, (actionMeanReward armVec q.1 q.2.2 + η) ∂ν =
        actionMeanReward armVec q.1 q.2.2 := fun q ↦ by
    have hν_int' : Integrable (fun η : ℝ ↦ η) ν := hν_int
    rw [integral_add (integrable_const _) hν_int', integral_const, smul_eq_mul, probReal_univ,
      one_mul, show ∫ η, η ∂ν = 0 from hν_mean, add_zero]
  simp_rw [hinner]

private lemma subg_push {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} {Y : α → ℝ} {m : ℝ}
    {c : ℝ≥0} (hY : Measurable Y) (hsub : HasSubgaussianMGF (fun x ↦ Y x - m) c μ₀) :
    HasSubgaussianMGF (fun r ↦ r - m) c (μ₀.map Y) := by
  have h1 : HasSubgaussianMGF id c (μ₀.map (fun x ↦ Y x - m)) :=
    (HasSubgaussianMGF.id_map_iff (hY.sub_const m).aemeasurable).2 hsub
  have h2 : μ₀.map (fun x ↦ Y x - m) = (μ₀.map Y).map (fun r ↦ r - m) :=
    (Measure.map_map (measurable_id.sub_const m) hY).symm
  rw [h2] at h1
  exact (HasSubgaussianMGF.id_map_iff (measurable_id.sub_const m).aemeasurable).1 h1

private lemma postJoint_ts_hypotheses_ae (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T)
    :
    ∀ᵐ h ∂(P.map (B.history t)),
      let μ := B.postJoint t h
      (∀ a : A, μ.real {p | p.2.2.1 = a} = μ.real {p | p.2.1 = a}) ∧
      IndepFun (fun p ↦ (p.1, p.2.1)) (fun p ↦ p.2.2.1) μ ∧
      Integrable (fun p ↦ p.2.2.2) μ ∧
      (∀ a : A, 0 < μ.real {p | p.2.2.1 = a} →
        (∫ p in {p | p.2.2.1 = a}, p.2.2.2 ∂μ) / μ.real {p | p.2.2.1 = a} =
          ∫ p, actionMeanReward armVec p.1 a ∂μ) ∧
      (∀ a : A, 0 < μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} →
        (∫ p in {p | p.2.1 = a ∧ p.2.2.1 = a}, p.2.2.2 ∂μ) /
            μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} =
          (∫ p in {p | p.2.1 = a}, actionMeanReward armVec p.1 a ∂μ) /
            μ.real {p | p.2.1 = a}) ∧
      (∀ a : A, 0 < μ.real {p | p.2.2.1 = a} →
        let νa := (μ[| {p | p.2.2.1 = a}]).map (fun p ↦ p.2.2.2)
        HasSubgaussianMGF (fun r ↦ r - ∫ y, y ∂νa) B.totalVarProxy νa) ∧
      Integrable (fun p ↦ ‖p.1‖) μ ∧
      (mutualInfo (μ.map fun p ↦ (p.2.1, (p.2.2.1, p.2.2.2)))).toReal =
        (sampleCondMutualInfo B.optimalArm (B.obs t) (B.history t) P h).toReal := by
  let ν : Measure ℝ := P.map (B.noise t)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (B.measurable_noise t) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hν_subg : HasSubgaussianMGF id B.vη ν :=
    (HasSubgaussianMGF.id_map_iff (B.measurable_noise t).aemeasurable).2 (B.hnoise_subg t)
  have hν_int : Integrable id ν := hν_subg.integrable
  have hν_mean : ∫ η, η ∂ν = 0 := by
    change ∫ η, id η ∂(P.map (B.noise t)) = 0
    rw [integral_map (B.measurable_noise t).aemeasurable aestronglyMeasurable_id]
    exact B.hnoise_mean t
  have hmi_ae : (fun h ↦ (B.postJoint t h).map (fun p ↦ (p.2.1, (p.2.2.1, p.2.2.2))))
      =ᵐ[P.map (B.history t)]
      condDistrib (fun ω ↦ (B.optimalArm ω, B.obs t ω)) (B.history t) P := by
    let ψ_mi : EuclideanSpace ℝ (Fin d) × A × A × ℝ → A × A × ℝ :=
      fun p ↦ (p.2.1, (p.2.2.1, p.2.2.2))
    have hψ_mi : Measurable ψ_mi :=
      (measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hcomp : ψ_mi ∘ (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω)) =
        fun ω ↦ (B.optimalArm ω, B.obs t ω) := rfl
    have hcd := (condDistrib_comp (μ := P) (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk ((B.hact_meas t).prodMk (B.hrew_meas t)))).aemeasurable
      hψ_mi).symm
    rw [hcomp] at hcd
    filter_upwards [hcd] with h hh
    rw [B.postJoint_def, ← hh, Kernel.map_apply _ hψ_mi]
  filter_upwards [postJoint_eq_map_noise_prod B t, postBase_indep_ae B t,
    postJoint_integrable_ae B t, B.hpost_subg t, hmi_ae] with
    h hdis ⟨hind_base, hmatch_base, hθ_base⟩ ⟨hrew_int, hnorm_joint, hnorm_base⟩
    hsubg_post hmi_h
  let μ := B.postJoint t h
  let β := B.postBase t h
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [ThompsonSamplingBandit.postJoint_def]
    infer_instance
  have hβ_prob : IsProbabilityMeasure β := by
    dsimp only [β]
    rw [ThompsonSamplingBandit.postBase_def]
    infer_instance
  let f : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ → EuclideanSpace ℝ (Fin d) × A × A × ℝ :=
    fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, actionMeanReward armVec p.1.1 p.1.2.2 + p.2)
  have hf_meas : Measurable f :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (((measurable_actionMeanReward_pair armVec).comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst)))).add
            measurable_snd)))
  have hμ_eq : μ = (β.prod ν).map f := hdis
  let proj : EuclideanSpace ℝ (Fin d) × A × A × ℝ → EuclideanSpace ℝ (Fin d) × A × A :=
    fun p ↦ (p.1, p.2.1, p.2.2.1)
  have hproj_meas : Measurable proj :=
    measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hμ_base : μ.map proj = β := by
    rw [hμ_eq, Measure.map_map hproj_meas hf_meas]
    change (β.prod ν).map Prod.fst = β
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hμ_real_proj : ∀ s, MeasurableSet s → μ.real (proj ⁻¹' s) = β.real s := fun s hs ↦ by
    rw [← hμ_base, map_measureReal_apply hproj_meas hs]
  have hprob_match : ∀ a : A, μ.real {p | p.2.2.1 = a} = μ.real {p | p.2.1 = a} := fun a ↦ by
    have h1 : μ.real {p | p.2.2.1 = a} = (β.map (fun q ↦ q.2.2)).real {a} := by
      have hm1 : (β.map (fun q ↦ q.2.2)).real {a} = β.real {q | q.2.2 = a} :=
        map_measureReal_apply (μ := β) (measurable_snd.comp measurable_snd)
          (measurableSet_singleton a)
      rw [hm1]
      exact hμ_real_proj {q | q.2.2 = a}
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton a))
    have h2 : μ.real {p | p.2.1 = a} = (β.map (fun q ↦ q.2.1)).real {a} := by
      have hm2 : (β.map (fun q ↦ q.2.1)).real {a} = β.real {q | q.2.1 = a} :=
        map_measureReal_apply (μ := β) (measurable_fst.comp measurable_snd)
          (measurableSet_singleton a)
      rw [hm2]
      exact hμ_real_proj {q | q.2.1 = a}
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
    rw [h1, h2, hmatch_base]
  have hindep : IndepFun (fun p ↦ (p.1, p.2.1)) (fun p ↦ p.2.2.1) μ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).aemeasurable).mpr ?_
    change μ.map (fun p ↦ ((p.1, p.2.1), p.2.2.1)) =
      (μ.map (fun p ↦ (p.1, p.2.1))).prod (μ.map (fun p ↦ p.2.2.1))
    have hp1 : μ.map (fun p ↦ ((p.1, p.2.1), p.2.2.1)) =
        β.map (fun q ↦ ((q.1, q.2.1), q.2.2)) := by
      have hm := Measure.map_map
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)) hproj_meas (μ := μ)
      rw [← hμ_base]
      exact hm.symm
    have hp2 : μ.map (fun p ↦ (p.1, p.2.1)) = β.map (fun q ↦ (q.1, q.2.1)) := by
      have hm := Measure.map_map
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hproj_meas (μ := μ)
      rw [← hμ_base]
      exact hm.symm
    have hp3 : μ.map (fun p ↦ p.2.2.1) = β.map (fun q ↦ q.2.2) := by
      have hm := Measure.map_map (measurable_snd.comp measurable_snd) hproj_meas (μ := μ)
      rw [← hμ_base]
      exact hm.symm
    rw [hp1, hp2, hp3]
    exact (indepFun_iff_map_prod_eq_prod_map_map (μ := β)
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable).1 hind_base
  have hrew_mean : ∀ a : A, 0 < μ.real {p | p.2.2.1 = a} →
      (∫ p in {p | p.2.2.1 = a}, p.2.2.2 ∂μ) / μ.real {p | p.2.2.1 = a} =
        ∫ p, actionMeanReward armVec p.1 a ∂μ := fun a ha_pos ↦ by
    have hμ_real_a : μ.real {p | p.2.2.1 = a} = β.real {q | q.2.2 = a} :=
      hμ_real_proj {q | q.2.2 = a}
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton a))
    have ha_ne0 : β {q | q.2.2 = a} ≠ 0 := by
      intro h0
      rw [hμ_real_a, Measure.real_def, h0, ENNReal.toReal_zero] at ha_pos
      exact lt_irrefl _ ha_pos
    have hset_int : ∫ p in {p | p.2.2.1 = a}, p.2.2.2 ∂μ =
        ∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 q.2.2 ∂β := by
      have hset := setIntegral_map (μ := β.prod ν)
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton a))
        (measurable_snd.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
        hf_meas.aemeasurable
      rw [hμ_eq]
      refine hset.trans ?_
      have hpre : f ⁻¹' {p | p.2.2.1 = a} = {q : EuclideanSpace ℝ (Fin d) × A × A | q.2.2 = a} ×ˢ
          Set.univ := by
        ext ⟨q, η⟩; simp [f]
      change ∫ x in f ⁻¹' {p | p.2.2.1 = a},
        (actionMeanReward armVec x.1.1 x.1.2.2 + x.2) ∂(β.prod ν) = _
      rw [hpre]
      exact cond_setIntegral_noise_reduce armVec hν_int hν_mean hnorm_base
        {q | q.2.2 = a} ((measurable_snd.comp measurable_snd) (measurableSet_singleton a))
    have hcongr_a : ∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 q.2.2 ∂β =
        ∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 a ∂β := by
      refine setIntegral_congr_fun
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton a)) fun q hq ↦ ?_
      rw [show q.2.2 = a from hq]
    have hind_θ_act : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin d) × A × A →
        EuclideanSpace ℝ (Fin d)) (fun q ↦ q.2.2) β :=
      hind_base.comp measurable_fst measurable_id
    have hcond_θ : (β[| {q | q.2.2 = a}]).map Prod.fst = β.map Prod.fst :=
      cond_prod_fst_eq_of_indepFun measurable_fst (measurable_snd.comp measurable_snd)
        hind_θ_act a ha_ne0
    have hdiv_eq : (∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 a ∂β) /
        β.real {q | q.2.2 = a} = ∫ q, actionMeanReward armVec q.1 a ∂β := by
      have hlhs : (∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 a ∂β) /
          β.real {q | q.2.2 = a} =
          ∫ x, actionMeanReward armVec x a ∂((β[| {q | q.2.2 = a}]).map Prod.fst) := by
        rw [integral_map measurable_fst.aemeasurable
          (measurable_actionMeanReward_arm armVec a).aestronglyMeasurable,
          ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
          inv_mul_eq_div, Measure.real_def]
      have hrhs : ∫ q, actionMeanReward armVec q.1 a ∂β =
          ∫ x, actionMeanReward armVec x a ∂(β.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable
          (measurable_actionMeanReward_arm armVec a).aestronglyMeasurable).symm
      rw [hlhs, hcond_θ, ← hrhs]
    have hμ_β : ∫ p, actionMeanReward armVec p.1 a ∂μ = ∫ q, actionMeanReward armVec q.1 a ∂β := by
      have hm := integral_map (μ := μ) hproj_meas.aemeasurable
        ((measurable_actionMeanReward_arm armVec a).comp measurable_fst).aestronglyMeasurable
      rw [← hμ_base]
      exact hm.symm
    rw [hset_int, hcongr_a, hμ_real_a, hdiv_eq, hμ_β]
  have hrew_cond_mean : ∀ a : A, 0 < μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} →
      (∫ p in {p | p.2.1 = a ∧ p.2.2.1 = a}, p.2.2.2 ∂μ) /
          μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} =
        (∫ p in {p | p.2.1 = a}, actionMeanReward armVec p.1 a ∂μ) /
          μ.real {p | p.2.1 = a} := fun a ha_pos ↦ by
    have hμ_aa : μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} = β.real {q | q.2.1 = a ∧ q.2.2 = a} :=
      hμ_real_proj {q | q.2.1 = a ∧ q.2.2 = a}
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton a)).inter
          ((measurable_snd.comp measurable_snd) (measurableSet_singleton a)))
    have ha_ne0 : β {q | q.2.1 = a ∧ q.2.2 = a} ≠ 0 := by
      intro h0
      rw [hμ_aa, Measure.real_def, h0, ENNReal.toReal_zero] at ha_pos
      exact lt_irrefl _ ha_pos
    have hprod_meas : β {q | q.2.1 = a ∧ q.2.2 = a} = β {q | q.2.1 = a} * β {q | q.2.2 = a} := by
      have hpre : {q : EuclideanSpace ℝ (Fin d) × A × A | q.2.1 = a ∧ q.2.2 = a} =
          (fun q ↦ (q.1, q.2.1)) ⁻¹' {z | z.2 = a} ∩ (fun q ↦ q.2.2) ⁻¹' {a} := by
        ext q; simp
      rw [hpre, (indepFun_iff_measure_inter_preimage_eq_mul.1 hind_base)
        {z : EuclideanSpace ℝ (Fin d) × A | z.2 = a} {a}
        (measurable_snd (measurableSet_singleton a)) (measurableSet_singleton a)]
      rfl
    have ha_opt_ne0 : β {q | q.2.1 = a} ≠ 0 := left_ne_zero_of_mul (hprod_meas ▸ ha_ne0)
    have ha_act_ne0 : β {q | q.2.2 = a} ≠ 0 := right_ne_zero_of_mul (hprod_meas ▸ ha_ne0)
    have hset_int : ∫ p in {p | p.2.1 = a ∧ p.2.2.1 = a}, p.2.2.2 ∂μ =
        ∫ q in {q | q.2.1 = a ∧ q.2.2 = a}, actionMeanReward armVec q.1 q.2.2 ∂β := by
      have hset := setIntegral_map (μ := β.prod ν)
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton a)).inter
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton a)))
        (measurable_snd.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
        hf_meas.aemeasurable
      rw [hμ_eq]
      refine hset.trans ?_
      have hpre : f ⁻¹' {p | p.2.1 = a ∧ p.2.2.1 = a} =
          {q : EuclideanSpace ℝ (Fin d) × A × A | q.2.1 = a ∧ q.2.2 = a} ×ˢ Set.univ := by
        ext ⟨q, η⟩; simp [f]
      change ∫ (x : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ) in f ⁻¹' {p | p.2.1 = a ∧ p.2.2.1 = a},
        (actionMeanReward armVec x.1.1 x.1.2.2 + x.2) ∂(β.prod ν) = _
      rw [hpre]
      exact cond_setIntegral_noise_reduce armVec hν_int hν_mean hnorm_base
        {q | q.2.1 = a ∧ q.2.2 = a}
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton a)).inter
          ((measurable_snd.comp measurable_snd) (measurableSet_singleton a)))
    have hcongr_aa : ∫ q in {q | q.2.1 = a ∧ q.2.2 = a}, actionMeanReward armVec q.1 q.2.2 ∂β =
        ∫ q in {q | q.2.1 = a ∧ q.2.2 = a}, actionMeanReward armVec q.1 a ∂β := by
      refine setIntegral_congr_fun
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton a)).inter
          ((measurable_snd.comp measurable_snd) (measurableSet_singleton a))) fun q hq ↦ ?_
      rw [show q.2.2 = a from hq.2]
    have hcond_opt : ((β[| {q | q.2.1 = a}]).map Prod.fst) =
        ((β[| {q | q.2.1 = a ∧ q.2.2 = a}]).map Prod.fst) := by
      ext s hs
      have hca1 := cond_apply ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
        (Prod.fst ⁻¹' s) (μ := β)
      have hca2 := cond_apply
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton a)).inter
          ((measurable_snd.comp measurable_snd) (measurableSet_singleton a)))
        (Prod.fst ⁻¹' s) (μ := β)
      rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs]
      change β[Prod.fst ⁻¹' s | (Prod.fst ∘ Prod.snd) ⁻¹' {a}] =
        β[Prod.fst ⁻¹' s | (Prod.fst ∘ Prod.snd) ⁻¹' {a} ∩ (Prod.snd ∘ Prod.snd) ⁻¹' {a}]
      rw [hca1, hca2]
      have hinter1 : β ((Prod.fst ∘ Prod.snd) ⁻¹' {a} ∩ Prod.fst ⁻¹' s) =
          β {q | q.1 ∈ s ∧ q.2.1 = a} := by
        congr 1; ext q; simp [and_comm]
      have hinter2 : β (((Prod.fst ∘ Prod.snd) ⁻¹' {a} ∩ (Prod.snd ∘ Prod.snd) ⁻¹' {a}) ∩
          Prod.fst ⁻¹' s) =
          β ((fun q ↦ (q.1, q.2.1)) ⁻¹' {z | z.1 ∈ s ∧ z.2 = a} ∩
            (fun q ↦ q.2.2) ⁻¹' {a}) := by
        congr 1; ext q
        simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
          Set.mem_singleton_iff, Set.mem_ofPred_eq]
        tauto
      have hpm : β ((Prod.fst ∘ Prod.snd) ⁻¹' {a} ∩ (Prod.snd ∘ Prod.snd) ⁻¹' {a}) =
          β {q | q.2.1 = a} * β {q | q.2.2 = a} := hprod_meas
      have hopt_eq : β ((Prod.fst ∘ Prod.snd) ⁻¹' {a}) = β {q | q.2.1 = a} := rfl
      rw [hinter1, hinter2, hpm, hopt_eq,
        (indepFun_iff_measure_inter_preimage_eq_mul.1 hind_base)
          {z : EuclideanSpace ℝ (Fin d) × A | z.1 ∈ s ∧ z.2 = a} {a}
          ((measurable_fst hs).inter (measurable_snd (measurableSet_singleton a)))
          (measurableSet_singleton a),
        ENNReal.mul_inv (Or.inl ha_opt_ne0) (Or.inl (measure_ne_top β _))]
      have hset_eq : (fun q : EuclideanSpace ℝ (Fin d) × A × A ↦ (q.1, q.2.1)) ⁻¹'
          {z | z.1 ∈ s ∧ z.2 = a} = {q | q.1 ∈ s ∧ q.2.1 = a} := rfl
      rw [hset_eq]
      calc (β {q | q.2.1 = a})⁻¹ * β {q | q.1 ∈ s ∧ q.2.1 = a}
          = (β {q | q.2.1 = a})⁻¹ * β {q | q.1 ∈ s ∧ q.2.1 = a} *
              ((β {q | q.2.2 = a})⁻¹ * β {q | q.2.2 = a}) := by
            rw [ENNReal.inv_mul_cancel ha_act_ne0 (measure_ne_top β _), mul_one]
        _ = (β {q | q.2.1 = a})⁻¹ * (β {q | q.2.2 = a})⁻¹ *
              (β {q | q.1 ∈ s ∧ q.2.1 = a} * β {q | q.2.2 = a}) := by ring
    have hdiv_aa : (∫ q in {q | q.2.1 = a ∧ q.2.2 = a}, actionMeanReward armVec q.1 a ∂β) /
        β.real {q | q.2.1 = a ∧ q.2.2 = a} =
        (∫ q in {q | q.2.1 = a}, actionMeanReward armVec q.1 a ∂β) / β.real {q | q.2.1 = a} := by
      have hl : (∫ q in {q | q.2.1 = a ∧ q.2.2 = a}, actionMeanReward armVec q.1 a ∂β) /
          β.real {q | q.2.1 = a ∧ q.2.2 = a} =
          ∫ x, actionMeanReward armVec x a ∂((β[| {q | q.2.1 = a ∧ q.2.2 = a}]).map Prod.fst) := by
        rw [integral_map measurable_fst.aemeasurable
          (measurable_actionMeanReward_arm armVec a).aestronglyMeasurable,
          ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
          inv_mul_eq_div, Measure.real_def]
      have hr : (∫ q in {q | q.2.1 = a}, actionMeanReward armVec q.1 a ∂β) /
          β.real {q | q.2.1 = a} =
          ∫ x, actionMeanReward armVec x a ∂((β[| {q | q.2.1 = a}]).map Prod.fst) := by
        rw [integral_map measurable_fst.aemeasurable
          (measurable_actionMeanReward_arm armVec a).aestronglyMeasurable,
          ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
          inv_mul_eq_div, Measure.real_def]
      rw [hl, hr, hcond_opt]
    have hμ_a : μ.real {p | p.2.1 = a} = β.real {q | q.2.1 = a} :=
      hμ_real_proj {q | q.2.1 = a}
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
    have hint_opt : ∫ p in {p | p.2.1 = a}, actionMeanReward armVec p.1 a ∂μ =
        ∫ q in {q | q.2.1 = a}, actionMeanReward armVec q.1 a ∂β := by
      have hset_a := setIntegral_map (μ := μ)
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
        ((measurable_actionMeanReward_arm armVec a).comp measurable_fst).aestronglyMeasurable
        hproj_meas.aemeasurable
      rw [← hμ_base]
      exact hset_a.symm
    rw [hset_int, hcongr_aa, hμ_aa, hdiv_aa, hμ_a, hint_opt]
  have hsubg_rew : ∀ a : A, 0 < μ.real {p | p.2.2.1 = a} →
      let νa := (μ[| {p | p.2.2.1 = a}]).map (fun p ↦ p.2.2.2)
      HasSubgaussianMGF (fun r ↦ r - ∫ y, y ∂νa) B.totalVarProxy νa := fun a ha_pos ↦ by
    intro νa
    have hμ_real_act : μ.real {p | p.2.2.1 = a} = β.real {q | q.2.2 = a} :=
      hμ_real_proj {q | q.2.2 = a}
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton a))
    have ha_ne0 : β {q | q.2.2 = a} ≠ 0 := by
      intro h0
      rw [hμ_real_act, Measure.real_def, h0, ENNReal.toReal_zero] at ha_pos
      exact lt_irrefl _ ha_pos
    have ha_μ_ne0 : μ {p | p.2.2.1 = a} ≠ 0 := by
      intro h0
      rw [Measure.real_def, h0, ENNReal.toReal_zero] at ha_pos
      exact lt_irrefl _ ha_pos
    have _ : IsProbabilityMeasure (μ[| {p | p.2.2.1 = a}]) := cond_isProbabilityMeasure ha_μ_ne0
    have hνa_eq : νa = ((β[| {q | q.2.2 = a}]).prod ν).map
        (fun p : (EuclideanSpace ℝ (Fin d) × A × A) × ℝ ↦
          actionMeanReward armVec p.1.1 a + p.2) := by
      have hres := Measure.restrict_map (μ := β.prod ν) hf_meas
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton a))
      have hpre : f ⁻¹' {p | p.2.2.1 = a} =
          {q : EuclideanSpace ℝ (Fin d) × A × A | q.2.2 = a} ×ˢ Set.univ := by
        ext ⟨q, η⟩; simp [f]
      have hmeas_eq : (β.prod ν) (f ⁻¹' {p | p.2.2.1 = a}) = β {q | q.2.2 = a} := by
        rw [hpre, Measure.prod_prod, measure_univ, mul_one]
      have hcond_eq : μ[| {p | p.2.2.1 = a}] = ((β[| {q | q.2.2 = a}]).prod ν).map f := by
        rw [hμ_eq, ProbabilityTheory.cond]
        change ((Measure.map f (β.prod ν))
            ((Prod.fst ∘ Prod.snd ∘ Prod.snd) ⁻¹' {a}))⁻¹ •
          ((Measure.map f (β.prod ν)).restrict ((Prod.fst ∘ Prod.snd ∘ Prod.snd) ⁻¹' {a})) = _
        rw [hres, Measure.map_apply hf_meas
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton a))]
        change ((β.prod ν) (f ⁻¹' {p | p.2.2.1 = a}))⁻¹ •
          Measure.map f ((β.prod ν).restrict (f ⁻¹' {p | p.2.2.1 = a})) = _
        rw [hmeas_eq, hpre, ← Measure.prod_restrict, Measure.restrict_univ,
          ← Measure.map_smul, ← Measure.prod_smul_left, ← ProbabilityTheory.cond]
        exact hf_meas.aemeasurable
      have hmap2 : (((β[| {q | q.2.2 = a}]).prod ν).map f).map (fun p ↦ p.2.2.2) =
          ((β[| {q | q.2.2 = a}]).prod ν).map ((fun p ↦ p.2.2.2) ∘ f) :=
        Measure.map_map (measurable_snd.comp (measurable_snd.comp measurable_snd)) hf_meas
      dsimp only [νa]
      rw [hcond_eq, hmap2]
      refine Measure.map_congr ?_
      have hae_q : ∀ᵐ q ∂(β[| {q | q.2.2 = a}]), q.2.2 = a :=
        ae_cond_mem ((measurable_snd.comp measurable_snd) (measurableSet_singleton a))
      have hae_prod : ∀ᵐ p ∂((β[| {q | q.2.2 = a}]).prod ν), p.1.2.2 = a :=
        Measure.quasiMeasurePreserving_fst.ae hae_q
      filter_upwards [hae_prod] with ⟨q, η⟩ hq
      dsimp only [Function.comp_apply, f]
      rw [show q.2.2 = a from hq]
    let Ω' := (EuclideanSpace ℝ (Fin d) × A × A) × ℝ
    let P' : Measure Ω' := (β[| {q | q.2.2 = a}]).prod ν
    have _ : IsProbabilityMeasure (β[| {q | q.2.2 = a}]) := cond_isProbabilityMeasure ha_ne0
    have _ : IsProbabilityMeasure P' := inferInstance
    let X1 : Ω' → ℝ := fun p ↦ actionMeanReward armVec p.1.1 a
    let X2 : Ω' → ℝ := Prod.snd
    have hX1_meas : Measurable X1 :=
      (measurable_actionMeanReward_arm armVec a).comp (measurable_fst.comp measurable_fst)
    have hX2_meas : Measurable X2 := measurable_snd
    have hind_X : X1 ⟂ᵢ[P'] X2 :=
      (indepFun_prod_fst_snd (β[| {q | q.2.2 = a}]) ν).comp
        ((measurable_actionMeanReward_arm armVec a).comp measurable_fst) measurable_id
    let π := condDistrib B.θ (B.history t) P h
    have hind_θ_act : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin d) × A × A →
        EuclideanSpace ℝ (Fin d)) (fun q ↦ q.2.2) β :=
      hind_base.comp measurable_fst measurable_id
    have hmap_X1 : P'.map X1 = π.map (fun θ ↦ actionMeanReward armVec θ a) := by
      have h1 : P'.map X1 = ((β[| {q | q.2.2 = a}]).map Prod.fst).map
          (fun θ ↦ actionMeanReward armVec θ a) := by
        rw [Measure.map_map (measurable_actionMeanReward_arm armVec a) measurable_fst]
        have hcomp : ((fun θ ↦ actionMeanReward armVec θ a) ∘ Prod.fst) ∘
            (Prod.fst : Ω' → EuclideanSpace ℝ (Fin d) × A × A) = X1 := rfl
        rw [← hcomp, ← Measure.map_map
          ((measurable_actionMeanReward_arm armVec a).comp measurable_fst) measurable_fst]
        simp [P']
      have hcond_act := cond_prod_fst_eq_of_indepFun measurable_fst
        (measurable_snd.comp measurable_snd) hind_θ_act a ha_ne0
      rw [h1]
      exact (congrArg (Measure.map fun θ ↦ actionMeanReward armVec θ a) hcond_act).trans
        (congrArg (Measure.map fun θ ↦ actionMeanReward armVec θ a) hθ_base)
    have hmap_X2 : P'.map X2 = ν := by
      dsimp only [P', X2]
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hX1_subg : HasSubgaussianMGF
        (fun p ↦ X1 p - ∫ y, actionMeanReward armVec y a ∂π) B.vθ P' := by
      have hpost_a := hsubg_post a
      change HasSubgaussianMGF
        (fun x ↦ actionMeanReward armVec x a -
          ∫ y, actionMeanReward armVec y a ∂π) B.vθ π at hpost_a
      have hmap_subg : HasSubgaussianMGF (fun r ↦ r - ∫ y, actionMeanReward armVec y a ∂π) B.vθ
          (P'.map X1) := by
        rw [hmap_X1]
        exact subg_push (measurable_actionMeanReward_arm armVec a) hpost_a
      exact HasSubgaussianMGF.of_map hX1_meas.aemeasurable hmap_subg
    have hX2_subg : HasSubgaussianMGF X2 B.vη P' := by
      have hmap_subg : HasSubgaussianMGF id B.vη (P'.map X2) := by rwa [hmap_X2]
      exact (HasSubgaussianMGF.id_map_iff hX2_meas.aemeasurable).1 hmap_subg
    have hind_sub : (fun p ↦ X1 p - ∫ y, actionMeanReward armVec y a ∂π) ⟂ᵢ[P'] X2 :=
      hind_X.comp (measurable_id.sub_const _) measurable_id
    have hsum_subg : HasSubgaussianMGF
        (fun p ↦ (X1 p + X2 p) - ∫ y, actionMeanReward armVec y a ∂π) B.totalVarProxy P' := by
      rw [ThompsonSamplingBandit.totalVarProxy_def]
      convert hX1_subg.add_of_indepFun hX2_subg hind_sub using 1
      ext p; ring
    have hmean_eq : ∫ y, y ∂νa = ∫ y, actionMeanReward armVec y a ∂π := by
      have hνa_map : νa = P'.map (fun p ↦ X1 p + X2 p) := hνa_eq
      have hint_map := integral_map (hX1_meas.add hX2_meas).aemeasurable aestronglyMeasurable_id
        (μ := P')
      rw [hνa_map]
      refine hint_map.trans ?_
      have hX1_int : Integrable X1 P' := by
        have hint_fst : Integrable
            (fun θ : EuclideanSpace ℝ (Fin d) ↦ actionMeanReward armVec θ a)
            ((B.postBase t h).map Prod.fst) :=
          (integrable_map_measure
            (measurable_actionMeanReward_arm armVec a).aestronglyMeasurable
            measurable_fst.aemeasurable).2
            (integrable_actionMeanReward_of_norm measurable_fst hnorm_base measurable_const)
        have hint_π : Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ actionMeanReward armVec θ a)
            π := by
          dsimp only [π]
          rw [← hθ_base]
          exact hint_fst
        have hint_map_X1 : Integrable id (P'.map X1) := by
          rw [hmap_X1]
          exact (integrable_map_measure aestronglyMeasurable_id
            (measurable_actionMeanReward_arm armVec a).aemeasurable).2 hint_π
        exact (integrable_map_measure aestronglyMeasurable_id hX1_meas.aemeasurable).mp
          hint_map_X1
      have hX2_int : Integrable X2 P' :=
        (integrable_map_measure aestronglyMeasurable_id hX2_meas.aemeasurable).mp
          (by rw [hmap_X2]; exact hν_int)
      change ∫ p, (X1 p + X2 p) ∂P' = _
      rw [integral_add hX1_int hX2_int]
      have h2zero : ∫ p, X2 p ∂P' = 0 := by
        change ∫ p, id (X2 p) ∂P' = 0
        rw [← integral_map hX2_meas.aemeasurable aestronglyMeasurable_id, hmap_X2]
        exact hν_mean
      have h1mean : ∫ p, X1 p ∂P' = ∫ y, actionMeanReward armVec y a ∂π := by
        change ∫ p, id (X1 p) ∂P' = _
        rw [← integral_map hX1_meas.aemeasurable aestronglyMeasurable_id, hmap_X1,
          integral_map (measurable_actionMeanReward_arm armVec a).aemeasurable
            aestronglyMeasurable_id]
        rfl
      rw [h1mean, h2zero, add_zero]
    rw [hmean_eq, hνa_eq]
    exact subg_push (hX1_meas.add hX2_meas) hsum_subg
  exact ⟨hprob_match, hindep, hrew_int, hrew_mean, hrew_cond_mean, hsubg_rew, hnorm_joint,
    by rw [hmi_h, sampleCondMutualInfo_def]⟩

/-- **Posterior Thompson Sampling subset information-ratio inequality** (`theory.tex`, Eq.
`eqn:standard_bound`, specialized to `S = Finset.univ` or arbitrary measurable `S` on
`ThompsonSamplingBandit`): for $(P_{\mathcal{D}_t})$-almost every history $h$,
$$\left(\sum_{a \in S} \mathbb{P}_t(A^* = a) \Delta_t(a)\right)^2 \le
2 (v_\theta + v_\eta) |S| \, I_t(A^*; (A_t, R_t)).$$ -/
theorem subset_info_ratio_bound_of_ts (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T)
    (S : Finset A) :
    ∀ᵐ h ∂(P.map (B.history t)),
      (∑ a ∈ S, postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a) ^ 2 ≤
        2 * (B.totalVarProxy : ℝ) * (S.card : ℝ) *
          (sampleCondMutualInfo B.optimalArm (B.obs t) (B.history t) P h).toReal := by
  filter_upwards [postJoint_ts_hypotheses_ae B t] with
    h ⟨hmatch, hind, hint, hmean, hcond, hsubg, _, hmi⟩
  have _ : IsProbabilityMeasure (B.postJoint t h) := by
    rw [ThompsonSamplingBandit.postJoint_def]
    infer_instance
  have hb := ts_subset_info_ratio_bound (B.postJoint t h) armVec hmatch hind hint hmean hcond
    B.totalVarProxy B.totalVarProxy_pos hsubg S
  rwa [hmi] at hb

end PosteriorDisintegrationAndInfoRatio

end Papers.arxiv_2302_03319
