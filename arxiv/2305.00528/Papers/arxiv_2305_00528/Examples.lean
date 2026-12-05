module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Adway Girish, Manjesh
   Kumar Hanawal, Nikhil Karamchandani, "ICQ: A Quantization Scheme for Best-Arm Identification
   Over Bit-Constrained Channels", arXiv:2305.00528 (v1), https://arxiv.org/abs/2305.00528v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2305_00528.Complexity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete 3-Arm Bernoulli Bandit Instantiation and Source Discrepancy Counterexamples

Constructs an explicit non-degenerate $3$-arm Bernoulli stochastic bandit with independent
$\mathrm{Uniform}([0, 1])$ learner initial guesses on an infinite product probability space,
verifies joint non-vacuity of `ICQ-SE` and `SE` (including asymptotic sample, round, and bit
complexity bounds), and proves genuine-carrier counterexamples and algebraic corrections for
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2305_00528.ThreeArmSampleSpace`, `Papers.arxiv_2305_00528.threeArmMeasure`,
  `Papers.arxiv_2305_00528.threeArmBernoulliBandit`,
  `Papers.arxiv_2305_00528.threeArmInitGuess`,
  `Papers.arxiv_2305_00528.threeArmBernoulliBandit_joint_guarantees`, and
  `Papers.arxiv_2305_00528.threeArmBernoulliBandit_complexity_isBigO`.
* `Papers.arxiv_2305_00528.concentratedTwoArmBandit`,
  `Papers.arxiv_2305_00528.uneditedSeSampleFormula`,
  `Papers.arxiv_2305_00528.uneditedIcqSampleFormula`,
  `Papers.arxiv_2305_00528.errata_lemma_U_ub_counterexample`,
  `Papers.arxiv_2305_00528.errata_unedited_sqrt_delta_counterexample`, and
  `Papers.arxiv_2305_00528.errata_appendix_log_ratio_correction`.

## Source correspondence

* `sections/setup.tex` (`\label{sec: problem_setup}`, `pics/setup.tex`), `sections/algo.tex`
  (`\label{algo: learner_side}`, `pics/quantscheme.tex`), `sections/analysis.tex`, and
  `sections/appendix.tex` (lines 96--122, 156--173).

## Formalization Notes

Genuine-carrier counterexamples and algebraic repairs for Lemma 5 (`analysis.tex:78-87` vs.
`appendix.tex:117`), Theorems 1 and 6 (`analysis.tex:6,93,97,101`, `appendix.tex:171-172`), and
`icqAppendixFactor` vs. `icqInflationFactor`.
-/

public section

namespace Papers.arxiv_2305_00528

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-! ### Non-degenerate 3-arm Bernoulli + $\mathrm{Uniform}([0, 1])$ product probability space -/

/-- Arm success probabilities $(3/4, 1/2, 1/4)$ in $[0, 1]$ for the $3$-arm Bernoulli bandit. -/
noncomputable def threeArmProb : Fin 3 → unitInterval
  | 0 => ⟨3 / 4, by norm_num⟩ | 1 => ⟨1 / 2, by norm_num⟩ | 2 => ⟨1 / 4, by norm_num⟩
@[simp] lemma coe_threeArmProb_zero : (threeArmProb 0 : ℝ) = 3 / 4 := by rfl
@[simp] lemma coe_threeArmProb_one : (threeArmProb 1 : ℝ) = 1 / 2 := by rfl
@[simp] lemma coe_threeArmProb_two : (threeArmProb 2 : ℝ) = 1 / 4 := by rfl

/-- Sample space `(Fin 3 → ℝ) × ((Fin 3 × ℕ) → Bool)` pairing learner initial-guess coordinates
with an infinite array of `{false, true}` arm-pull outcomes. -/
abbrev ThreeArmSampleSpace : Type := (Fin 3 → ℝ) × ((Fin 3 × ℕ) → Bool)

local instance instIsProbabilityMeasureVolumeRestrictUnitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Product probability measure on `ThreeArmSampleSpace` combining three independent
$\mathrm{Uniform}([0, 1])$ initial-guess coordinates with independent $\mathrm{Bernoulli}(p_j)$
coordinates across all $(j, t) \in \mathrm{Fin}\,3 \times \mathbb{N}$. -/
noncomputable def threeArmMeasure : Measure ThreeArmSampleSpace :=
  (Measure.pi (fun _ : Fin 3 ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).prod
    (Measure.infinitePi (fun p : Fin 3 × ℕ ↦ bernoulliMeasure true false (threeArmProb p.1)))
lemma threeArmMeasure_def :
    threeArmMeasure = (Measure.pi (fun _ : Fin 3 ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).prod
      (Measure.infinitePi (fun p : Fin 3 × ℕ ↦
        bernoulliMeasure true false (threeArmProb p.1))) := by rfl

/-- `threeArmMeasure` is a probability measure on `ThreeArmSampleSpace`. -/
instance instIsProbabilityMeasureThreeArmMeasure : IsProbabilityMeasure threeArmMeasure := by
  rw [threeArmMeasure_def]; infer_instance

/-- Clamped initial learner guess $\tilde{\mu}_{j, 0}(\omega) = \max(0, \min(1, \omega_1(j)))$. -/
def threeArmInitGuess (j : Fin 3) (ω : ThreeArmSampleSpace) : ℝ := max 0 (min 1 (ω.1 j))
lemma threeArmInitGuess_def (j : Fin 3) (ω : ThreeArmSampleSpace) :
    threeArmInitGuess j ω = max 0 (min 1 (ω.1 j)) := by rfl

/-- Every learner initial guess `threeArmInitGuess j ω` lies pointwise in $[0, 1]$. -/
theorem threeArmInitGuess_mem_Icc (j : Fin 3) (ω : ThreeArmSampleSpace) :
    threeArmInitGuess j ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Measurability of `threeArmInitGuess j`. -/
theorem measurable_threeArmInitGuess (j : Fin 3) : Measurable (threeArmInitGuess j) := by
  rw [funext (threeArmInitGuess_def j)]
  exact measurable_const.max (measurable_const.min ((measurable_pi_apply j).comp measurable_fst))

private lemma hasLaw_clamp_unitIcc :
    HasLaw (fun x : ℝ ↦ max 0 (min 1 x))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine HasLaw.id.congr ?_; filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp [min_eq_right hx.2, max_eq_right hx.1]

/-- Each learner initial guess `threeArmInitGuess j` has exact $\mathrm{Uniform}([0, 1])$ law
`volume.restrict (Set.Icc 0 1)` under `threeArmMeasure` (Algorithm 1, line 9). -/
theorem hasLaw_threeArmInitGuess (j : Fin 3) :
    HasLaw (threeArmInitGuess j) (volume.restrict (Set.Icc (0 : ℝ) 1)) threeArmMeasure := by
  have hfst : MeasurePreserving Prod.fst threeArmMeasure
      (Measure.infinitePi (fun _ : Fin 3 ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [threeArmMeasure_def, ← Measure.infinitePi_eq_pi]; exact measurePreserving_fst
  exact hasLaw_clamp_unitIcc.fun_comp ((measurePreserving_eval_infinitePi _ j).comp hfst).hasLaw

/-- Joint independence of `threeArmInitGuess` across $j \in \mathrm{Fin}\,3$. -/
theorem iIndepFun_threeArmInitGuess : iIndepFun threeArmInitGuess threeArmMeasure := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hm_clamp : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hm_pi : Measurable (fun x : Fin 3 → ℝ ↦ fun j : Fin 3 ↦ clamp (x j)) :=
    measurable_pi_iff.mpr fun j ↦ hm_clamp.comp (measurable_pi_apply j)
  have hae := (measurable_pi_iff.mpr measurable_threeArmInitGuess).aemeasurable
    (μ := threeArmMeasure)
  rw [iIndepFun_iff_hasLaw_Pi_infinitePi hasLaw_threeArmInitGuess hae]; refine ⟨hae, ?_⟩
  have hfst_eq : threeArmMeasure.map Prod.fst = Measure.infinitePi (fun _ : Fin 3 ↦ μ₀) := by
    rw [threeArmMeasure_def, ← Measure.infinitePi_eq_pi]; exact measurePreserving_fst.map_eq
  change Measure.map ((fun x : Fin 3 → ℝ ↦ fun j ↦ clamp (x j)) ∘ Prod.fst) threeArmMeasure = _
  rw [← Measure.map_map hm_pi measurable_fst, hfst_eq, Measure.infinitePi_map_pi _ fun _ ↦ hm_clamp]
  simp [hasLaw_clamp_unitIcc.map_eq, μ₀, clamp]

/-- `{0, 1}`-valued Bernoulli reward process `r_{j, t}(ω)` on `ThreeArmSampleSpace`. -/
def threeArmReward (j : Fin 3) (t : ℕ) (ω : ThreeArmSampleSpace) : ℝ := if ω.2 (j, t) then 1 else 0
lemma threeArmReward_def (j : Fin 3) (t : ℕ) (ω : ThreeArmSampleSpace) :
    threeArmReward j t ω = if ω.2 (j, t) then 1 else 0 := by rfl

private lemma measurePreserving_coord_snd (p : Fin 3 × ℕ) :
    MeasurePreserving (fun ω : ThreeArmSampleSpace ↦ ω.2 p) threeArmMeasure
      (bernoulliMeasure true false (threeArmProb p.1)) := by
  have hsnd : MeasurePreserving Prod.snd threeArmMeasure
      (Measure.infinitePi (fun q : Fin 3 × ℕ ↦ bernoulliMeasure true false (threeArmProb q.1))) :=
    by rw [threeArmMeasure_def]; exact measurePreserving_snd
  exact (measurePreserving_eval_infinitePi _ p).comp hsnd
private lemma iIndepFun_coord_snd :
    iIndepFun (fun q : Fin 3 × ℕ ↦ fun ω : ThreeArmSampleSpace ↦ ω.2 q) threeArmMeasure := by
  have hm : ∀ q : Fin 3 × ℕ, Measurable (fun ω : ThreeArmSampleSpace ↦ ω.2 q) :=
    fun q ↦ (measurable_pi_apply q).comp measurable_snd
  rw [iIndepFun_iff_hasLaw_Pi_infinitePi (fun q ↦ (measurePreserving_coord_snd q).hasLaw)
    (measurable_pi_iff.mpr hm).aemeasurable]
  exact ⟨(measurable_pi_iff.mpr hm).aemeasurable, by
    rw [threeArmMeasure_def]; exact measurePreserving_snd.map_eq⟩
private lemma hasLaw_scaled_coord (f : Bool → ℝ) (j : Fin 3) (t : ℕ) :
    HasLaw (fun ω : ThreeArmSampleSpace ↦ f (ω.2 (j, t)))
      (bernoulliMeasure (f true) (f false) (threeArmProb j)) threeArmMeasure := by
  have hmp := measurePreserving_coord_snd (j, t)
  refine ⟨((measurable_of_countable f).comp hmp.measurable).aemeasurable, ?_⟩
  change Measure.map (f ∘ fun ω : ThreeArmSampleSpace ↦ ω.2 (j, t)) threeArmMeasure = _
  rw [← Measure.map_map (measurable_of_countable f) hmp.measurable, hmp.map_eq,
    map_bernoulliMeasure]
private lemma integral_scaled_coord (f : Bool → ℝ) (j : Fin 3) :
    ∫ ω, f (ω.2 (j, 0)) ∂threeArmMeasure =
      (threeArmProb j : ℝ) * f true + (1 - (threeArmProb j : ℝ)) * f false := by
  rw [(hasLaw_scaled_coord f j 0).integral_eq, integral_bernoulliMeasure]; simp [smul_eq_mul]

private noncomputable def mkScaledBandit {K : ℕ} (rew : Fin K → ℕ → ThreeArmSampleSpace → ℝ)
    (emb : Fin K → Fin 3) (hemb : Function.Injective emb) (scale : Fin K → Bool → ℝ)
    (heq : ∀ j t ω, rew j t ω = scale j (ω.2 (emb j, t))) (a b σ : ℝ) (lo hi : Fin K → ℝ)
    (hIcc : ∀ j t ω, rew j t ω ∈ Set.Icc a b) (hsub : ∀ j ω, rew j 0 ω ∈ Set.Icc (lo j) (hi j))
    (hlo : ∀ j, lo j ≤ hi j) (hσ : ∀ j, (hi j - lo j) / 2 = σ) :
    StochasticBandit ThreeArmSampleSpace threeArmMeasure K a b σ :=
  have hm : ∀ j t, Measurable (rew j t) := fun j t ↦ by
    rw [funext (heq j t)]
    exact (measurable_of_countable _).comp ((measurable_pi_apply (emb j, t)).comp measurable_snd)
  { reward := rew
    indep_rewards := by
      have hinj : Function.Injective (fun p : Fin K × ℕ ↦ (emb p.1, p.2)) := fun p q h ↦
        Prod.ext (hemb (Prod.mk.inj h).1) (Prod.mk.inj h).2
      have hpre := (iIndepFun_coord_snd.precomp hinj).comp
        (fun p : Fin K × ℕ ↦ scale p.1) (fun _ ↦ measurable_of_countable _)
      exact hpre.congr fun p ↦ Filter.Eventually.of_forall fun ω ↦ (heq p.1 p.2 ω).symm
    identDistrib_pulls := fun j t ↦ by
      have hl : ∀ s, HasLaw (rew j s)
          (bernoulliMeasure (scale j true) (scale j false) (threeArmProb (emb j)))
          threeArmMeasure :=
        fun s ↦ by rw [funext (heq j s)]; exact hasLaw_scaled_coord (scale j) (emb j) s
      exact ⟨(hl t).aemeasurable, (hl 0).aemeasurable, (hl t).map_eq.trans (hl 0).map_eq.symm⟩
    measurable_reward := hm
    reward_mem_Icc := hIcc
    subgaussian := fun j ↦ by
      have hbase := hasSubgaussianMGF_of_mem_Icc (μ := threeArmMeasure) (hm j 0).aemeasurable
        (Filter.Eventually.of_forall (hsub j))
      have hpar : ((‖hi j - lo j‖₊ / 2) ^ 2 : ℝ≥0) = NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
        ext; push_cast; rw [Real.norm_of_nonneg (sub_nonneg.mpr (hlo j)), hσ j]
      rwa [hpar] at hbase }

/-- Joint independence between `threeArmInitGuess` and `threeArmReward` under `threeArmMeasure`. -/
theorem indepFun_threeArmInitGuess_reward :
    IndepFun (fun ω j ↦ threeArmInitGuess j ω)
      (fun ω (p : Fin 3 × ℕ) ↦ threeArmReward p.1 p.2 ω) threeArmMeasure := by
  have hbase : IndepFun Prod.fst Prod.snd threeArmMeasure := by
    rw [threeArmMeasure_def]
    exact (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw).mpr HasLaw.id
  exact hbase.comp (measurable_pi_iff.mpr fun j ↦
      (measurable_const.max (measurable_const.min measurable_id)).comp (measurable_pi_apply j))
    (measurable_pi_iff.mpr fun p ↦ (measurable_of_countable
      (fun b : Bool ↦ (if b then 1 else 0 : ℝ))).comp (measurable_pi_apply p))

/-- Every sample `threeArmReward j t` has exact $\mathrm{Bernoulli}(p_j)$ law on $\{1, 0\}$. -/
theorem hasLaw_threeArmReward (j : Fin 3) (t : ℕ) :
    HasLaw (threeArmReward j t) (bernoulliMeasure (1 : ℝ) 0 (threeArmProb j)) threeArmMeasure :=
  hasLaw_scaled_coord (fun b ↦ if b then 1 else 0) j t

/-- Positive-variance non-degeneracy of `threeArmReward` on both outcomes $1$ and $0$. -/
theorem threeArmReward_prob_one_and_zero (j : Fin 3) (t : ℕ) :
    threeArmMeasure.real {ω | threeArmReward j t ω = 1} = (threeArmProb j : ℝ) ∧
      threeArmMeasure.real {ω | threeArmReward j t ω = 0} = 1 - (threeArmProb j : ℝ) := by
  have hlaw := hasLaw_threeArmReward j t
  exact ⟨by rw [hlaw.measureReal_eq (measurableSet_singleton (1 : ℝ))]; simp,
    by rw [hlaw.measureReal_eq (measurableSet_singleton (0 : ℝ))]; simp⟩

/-- Concrete $3$-arm $[0, 1]$-bounded $(1/2)^2$-subgaussian Bernoulli bandit with arm means
$(3/4, 1/2, 1/4)$. -/
noncomputable def threeArmBernoulliBandit :
    StochasticBandit ThreeArmSampleSpace threeArmMeasure 3 0 1 (1 / 2) :=
  mkScaledBandit threeArmReward id Function.injective_id (fun _ b ↦ if b then 1 else 0)
    (fun _ _ _ ↦ rfl) 0 1 (1 / 2) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ _ _ ↦ by rw [threeArmReward_def]; split_ifs <;> constructor <;> norm_num)
    (fun _ _ ↦ by rw [threeArmReward_def]; split_ifs <;> constructor <;> norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
@[simp] lemma threeArmBernoulliBandit_reward :
    threeArmBernoulliBandit.reward = threeArmReward := by rfl
/-- Mean reward $\mu_0 = 3/4$ of optimal arm `0` in `threeArmBernoulliBandit`. -/
@[simp] theorem threeArmBernoulliBandit_armMean_zero :
    threeArmBernoulliBandit.armMean 0 = 3 / 4 := (StochasticBandit.armMean_def _ 0).trans
  ((integral_scaled_coord (fun b ↦ if b then 1 else 0) 0).trans (by norm_num))
/-- Mean reward $\mu_1 = 1/2$ of arm `1` in `threeArmBernoulliBandit`. -/
@[simp] theorem threeArmBernoulliBandit_armMean_one :
    threeArmBernoulliBandit.armMean 1 = 1 / 2 := (StochasticBandit.armMean_def _ 1).trans
  ((integral_scaled_coord (fun b ↦ if b then 1 else 0) 1).trans (by norm_num))
/-- Mean reward $\mu_2 = 1/4$ of arm `2` in `threeArmBernoulliBandit`. -/
@[simp] theorem threeArmBernoulliBandit_armMean_two :
    threeArmBernoulliBandit.armMean 2 = 1 / 4 := (StochasticBandit.armMean_def _ 2).trans
  ((integral_scaled_coord (fun b ↦ if b then 1 else 0) 2).trans (by norm_num))
/-- Suboptimality gap $\Delta_1 = 1/4$ of arm `1` in `threeArmBernoulliBandit`. -/
@[simp] theorem threeArmBernoulliBandit_suboptimalityGap_one :
    threeArmBernoulliBandit.suboptimalityGap 1 = 1 / 4 := by
  rw [StochasticBandit.suboptimalityGap_def]; norm_num
/-- Suboptimality gap $\Delta_2 = 1/2$ of arm `2` in `threeArmBernoulliBandit`. -/
@[simp] theorem threeArmBernoulliBandit_suboptimalityGap_two :
    threeArmBernoulliBandit.suboptimalityGap 2 = 1 / 2 := by
  rw [StochasticBandit.suboptimalityGap_def]; norm_num
/-- Arm `0` is the unique optimal arm of `threeArmBernoulliBandit`. -/
theorem threeArmBernoulliBandit_unique_best : ∀ j : Fin 3, j ≠ 0 →
    threeArmBernoulliBandit.armMean j < threeArmBernoulliBandit.armMean 0 := by
  intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num

/-- Joint concrete instantiation of `ICQ-SE` ($B = 3$, $\alpha = 2$) and `SE` ($\alpha = 2$) on
`threeArmBernoulliBandit` with `threeArmInitGuess`: for every $\delta \in (0, 1]$, quantized bad
events reduce to empirical bad events with probability at most $\delta$, arm `0` stays active across
all rounds with probability at least $1 - \delta$, $U(i, \delta) \le 2c\, U'(i, \delta)$ holds for
all $i \ge 1$, and both `ICQ-SE` and `SE` satisfy `IsSoundBAIStrategy`. -/
theorem threeArmBernoulliBandit_joint_guarantees {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (icqBadEvent threeArmBernoulliBandit.reward threeArmInitGuess
        threeArmBernoulliBandit.armMean 0 1 3 (1 / 2) (expBatch 2) δ ⊆
      empiricalBadEvent threeArmBernoulliBandit.reward threeArmBernoulliBandit.armMean
        (1 / 2) (expBatch 2) δ) ∧
    (threeArmMeasure.real (icqBadEvent threeArmBernoulliBandit.reward threeArmInitGuess
        threeArmBernoulliBandit.armMean 0 1 3 (1 / 2) (expBatch 2) δ) ≤ δ) ∧
    (1 - δ ≤ threeArmMeasure.real {ω | ∀ i : ℕ, (0 : Fin 3) ∈
        icqActiveSet threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
          (expBatch 2) δ i ω}) ∧
    (∀ i : ℕ, 1 ≤ i → learnerConfWidth 0 1 3 (1 / 2) 3 (expBatch 2) i δ ≤
      2 * icqInflationFactor 3 2 * agentConfWidth (1 / 2) 3 (expBatch 2) i δ) ∧
    IsSoundBAIStrategy threeArmMeasure
      (icqSampleComplexity threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
        (expBatch 2) δ)
      (icqRecommendedArm threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
        (expBatch 2) δ) δ ∧
    IsSoundBAIStrategy threeArmMeasure
      (seSampleComplexity threeArmBernoulliBandit.reward (1 / 2) (expBatch 2) δ)
      (seRecommendedArm threeArmBernoulliBandit.reward (1 / 2) (expBatch 2) δ) δ := by
  have hb : ∀ m : ℕ, 1 ≤ m → 1 ≤ expBatch 2 m := fun _ hm ↦ one_le_expBatch (by norm_num) hm
  exact ⟨icqBadEvent_subset_empiricalBadEvent threeArmBernoulliBandit
      threeArmInitGuess_mem_Icc 3 (expBatch 2) δ,
    measureReal_icqBadEvent_le threeArmBernoulliBandit (by norm_num)
      threeArmInitGuess_mem_Icc 3 hb hδ0,
    measureReal_bestArm_mem_icqActiveSet_ge threeArmBernoulliBandit (by norm_num)
      threeArmInitGuess_mem_Icc 3 hb threeArmBernoulliBandit_unique_best hδ0 hδ1,
    fun i hi ↦ learnerConfWidth_le_two_mul_icqInflationFactor_of_hoeffding (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hδ0 hδ1 hi,
    icqSE_isSoundBAIStrategy threeArmBernoulliBandit (by norm_num)
      threeArmInitGuess_mem_Icc 3 hb threeArmBernoulliBandit_unique_best hδ0,
    se_isSoundBAIStrategy threeArmBernoulliBandit (by norm_num) hb
      threeArmBernoulliBandit_unique_best hδ0⟩

/-! ### Source discrepancy counterexamples and exact algebraic corrections -/

/-- Strict gap $c_{\mathrm{app}} < c$ between the appendix and main-text inflation factors for
$\alpha < 2^{2B}$. -/
theorem icqAppendixFactor_lt_icqInflationFactor {B α : ℕ} (hα : α < 2 ^ (2 * B)) :
    icqAppendixFactor B α < icqInflationFactor B α := by
  rw [icqAppendixFactor_def, icqInflationFactor_def]
  have hden : 0 < (2 ^ B : ℝ) - Real.sqrt (α : ℝ) := sub_pos.mpr (sqrt_natCast_lt_two_pow hα)
  exact mul_lt_mul_of_pos_right (by gcongr; norm_num) (div_pos (by positivity) hden)

/-- Concentrated $2$-arm Bernoulli reward process supported in $[50/100, 52/100]$ and
$[48/100, 50/100]$ inside $[0, 1]$. -/
noncomputable def concentratedTwoArmReward (j : Fin 2) (t : ℕ) (ω : ThreeArmSampleSpace) : ℝ :=
  if j = 0 then (if ω.2 (0, t) then 52 / 100 else 50 / 100)
  else (if ω.2 (1, t) then 50 / 100 else 48 / 100)
lemma concentratedTwoArmReward_def (j : Fin 2) (t : ℕ) (ω : ThreeArmSampleSpace) :
    concentratedTwoArmReward j t ω = if j = 0 then (if ω.2 (0, t) then 52 / 100 else 50 / 100)
      else (if ω.2 (1, t) then 50 / 100 else 48 / 100) := by rfl
private noncomputable def concentratedArmScale : Fin 2 → Bool → ℝ
  | 0, b => if b then 52 / 100 else 50 / 100 | 1, b => if b then 50 / 100 else 48 / 100
private lemma concentratedTwoArmReward_eq_scale (j : Fin 2) (t : ℕ) (ω : ThreeArmSampleSpace) :
    concentratedTwoArmReward j t ω = concentratedArmScale j (ω.2 (j.castSucc, t)) := by
  fin_cases j <;> rfl

/-- Genuine $2$-arm $[0, 1]$-bounded stochastic bandit on `ThreeArmSampleSpace` with subgaussian
parameter $\sigma = 1 / 100 > 0$ (via Hoeffding's lemma on $[0.50, 0.52]$ and $[0.48, 0.50]$). -/
noncomputable def concentratedTwoArmBandit :
    StochasticBandit ThreeArmSampleSpace threeArmMeasure 2 0 1 (1 / 100) :=
  mkScaledBandit concentratedTwoArmReward Fin.castSucc (fun _ _ h ↦ Fin.castSucc_inj.mp h)
    concentratedArmScale concentratedTwoArmReward_eq_scale 0 1 (1 / 100)
    (fun | 0 => 50 / 100 | 1 => 48 / 100) (fun | 0 => 52 / 100 | 1 => 50 / 100)
    (fun _ _ _ ↦ by rw [concentratedTwoArmReward_def]; split_ifs <;> constructor <;> norm_num)
    (fun j _ ↦ by rw [concentratedTwoArmReward_eq_scale]; fin_cases j <;>
      dsimp [concentratedArmScale] <;> split_ifs <;> constructor <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
@[simp] lemma concentratedTwoArmBandit_reward :
    concentratedTwoArmBandit.reward = concentratedTwoArmReward := by rfl
/-- Mean reward $\mu_0 = 103 / 200$ of optimal arm `0` in `concentratedTwoArmBandit`. -/
@[simp] theorem concentratedTwoArmBandit_armMean_zero :
    concentratedTwoArmBandit.armMean 0 = 103 / 200 := by
  rw [StochasticBandit.armMean_def, concentratedTwoArmBandit_reward,
    funext (concentratedTwoArmReward_eq_scale 0 0), integral_scaled_coord]
  norm_num [concentratedArmScale]
/-- Mean reward $\mu_1 = 49 / 100$ of arm `1` in `concentratedTwoArmBandit`. -/
@[simp] theorem concentratedTwoArmBandit_armMean_one :
    concentratedTwoArmBandit.armMean 1 = 49 / 100 := by
  rw [StochasticBandit.armMean_def, concentratedTwoArmBandit_reward,
    funext (concentratedTwoArmReward_eq_scale 1 0), integral_scaled_coord]
  norm_num [concentratedArmScale]
/-- Arm `0` is the unique optimal arm of `concentratedTwoArmBandit`. -/
theorem concentratedTwoArmBandit_unique_best : ∀ j : Fin 2, j ≠ 0 →
    concentratedTwoArmBandit.armMean j < concentratedTwoArmBandit.armMean 0 := by
  intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num

/-- Counterexample to the unedited statement of Lemma 5 (`sections/analysis.tex:78-87`) without the
small-$\delta$ condition $\delta \le 4 K \alpha^2 \exp(-(b - a)^2 / (2 \sigma^2))$ from
`sections/appendix.tex:117`: on `concentratedTwoArmBandit` ($[0, 1]$-bounded, $\sigma = 1 / 100$,
unique best arm `0`) with $B = 1$, $\alpha = 2 < 2^{2B}$, $\delta = 1 / 2 \in (0, 1)$, and $i = 1$,
$2c\, U'(1, 1/2) < U(1, 1/2)$. -/
theorem errata_lemma_U_ub_counterexample :
    ∃ (M : StochasticBandit ThreeArmSampleSpace threeArmMeasure 2 0 1 (1 / 100)),
      (∀ j : Fin 2, j ≠ 0 → M.armMean j < M.armMean 0) ∧
      1 ≤ (1 : ℕ) ∧ 1 < (2 : ℕ) ∧ (2 : ℕ) < 2 ^ (2 * 1) ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      2 * icqInflationFactor 1 2 * agentConfWidth (1 / 100) 2 (expBatch 2) 1 (1 / 2) <
        learnerConfWidth 0 1 1 (1 / 100) 2 (expBatch 2) 1 (1 / 2) := by
  refine ⟨concentratedTwoArmBandit, concentratedTwoArmBandit_unique_best,
    le_rfl, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  set U' : ℝ := agentConfWidth (1 / 100) 2 (expBatch 2) 1 (1 / 2)
  have hU'_nn : 0 ≤ U' := agentConfWidth_nonneg (by norm_num) 2 (expBatch 2) 1 (1 / 2)
  have h64_lt : (64 : ℝ) < Real.exp 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (64 : ℝ) < 2 ^ 7).trans
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
  have hlog64 : Real.log 64 < 9 :=
    ((Real.log_lt_log (by norm_num) h64_lt).trans_eq (Real.log_exp 7)).trans (by norm_num)
  have hU'_lt : U' < 3 / 100 := by
    dsimp [U']; rw [agentConfWidth_def, cumPulls_expBatch (by norm_num) le_rfl,
      show 2 * Real.log (4 * ((2 : ℕ) : ℝ) * (((2 ^ 1 : ℕ) : ℝ) ^ 2) / (1 / 2)) /
        ((2 ^ 1 : ℕ) : ℝ) = Real.log 64 by push_cast; norm_num]
    linarith [(Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num)) hlog64).trans_eq
      (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] : Real.sqrt 9 = 3)]
  have hc_lt : icqInflationFactor 1 2 < 8 := by
    rw [icqInflationFactor_def, pow_one]; push_cast
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt_sqrt (by norm_num)
      (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    rw [show 1 + 2 / (2 : ℝ) = 2 by norm_num, ← mul_div_assoc, div_lt_iff₀ (by linarith)]; linarith
  have hc_pos : 0 < icqInflationFactor 1 2 :=
    zero_lt_one.trans (one_lt_icqInflationFactor (by norm_num))
  have hrhs : 1 / 2 ≤ learnerConfWidth 0 1 1 (1 / 100) 2 (expBatch 2) 1 (1 / 2) := by
    rw [learnerConfWidth_succ, learnerConfWidth_zero]
    change 1 / 2 ≤ (1 / (2 ^ 1 : ℝ)) * (U' + (1 - 0)) + U'; linarith
  nlinarith

/-- Literal unedited `SE` sample-complexity sum (`sections/analysis.tex:6`, $\sqrt{4K\delta}$). -/
noncomputable def uneditedSeSampleFormula (α K : ℕ) [NeZero K]
    (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase 0, (102 * (α : ℝ) * σ ^ 2 / (Δ j) ^ 2 *
    Real.log (64 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) * δ) / (Δ j) ^ 2) + 1)
lemma uneditedSeSampleFormula_def (α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    uneditedSeSampleFormula α K σ Δ δ = ∑ j ∈ Finset.univ.erase 0,
      (102 * (α : ℝ) * σ ^ 2 / (Δ j) ^ 2 *
        Real.log (64 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) * δ) / (Δ j) ^ 2) + 1) := by rfl

/-- Literal unedited `ICQ-SE` sample-complexity sum (`sections/analysis.tex:93`,
$\sqrt{4K\delta}$). -/
noncomputable def uneditedIcqSampleFormula (B α K : ℕ) [NeZero K]
    (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase 0, (410 * (α : ℝ) * (icqInflationFactor B α) ^ 2 * σ ^ 2 / (Δ j) ^ 2 *
    Real.log (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2 *
      Real.sqrt (4 * (K : ℝ) * δ) / (Δ j) ^ 2) + 1)
lemma uneditedIcqSampleFormula_def (B α K : ℕ) [NeZero K] (σ : ℝ) (Δ : Fin K → ℝ) (δ : ℝ) :
    uneditedIcqSampleFormula B α K σ Δ δ = ∑ j ∈ Finset.univ.erase 0,
      (410 * (α : ℝ) * (icqInflationFactor B α) ^ 2 * σ ^ 2 / (Δ j) ^ 2 *
        Real.log (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2 *
          Real.sqrt (4 * (K : ℝ) * δ) / (Δ j) ^ 2) + 1) := by rfl

private lemma unedited_arm_neg_eventually (A B_num : ℝ) {Δ_sq : ℝ}
    (hA : 0 < A) (hB : 0 < B_num) (hΔ : 0 < Δ_sq) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      A / Δ_sq * Real.log (B_num * Real.sqrt (4 * (3 : ℝ) * δ) / Δ_sq) + 1 < 0 := by
  let c := A / Δ_sq; have hc : 0 < c := div_pos hA hΔ
  let δ₀ : ℝ := (Δ_sq * Real.exp (-1 / c) / B_num) ^ 2 / 12; rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (by positivity : 0 < δ₀)] with δ (hlt : δ < δ₀) (h0 : 0 < δ)
  have hsq : Real.sqrt (4 * (3 : ℝ) * δ) < Δ_sq * Real.exp (-1 / c) / B_num :=
    (Real.sqrt_lt_sqrt (by positivity) (by dsimp [δ₀] at hlt; linarith)).trans_eq
      (Real.sqrt_sq (by positivity))
  have harg_lt : B_num * Real.sqrt (4 * (3 : ℝ) * δ) / Δ_sq < Real.exp (-1 / c) := by
    rw [div_lt_iff₀ hΔ, mul_comm (Real.exp _)]; linarith [(lt_div_iff₀ hB).mp hsq]
  have hprod := mul_lt_mul_of_pos_left
    ((Real.log_lt_log (by positivity) harg_lt).trans_eq (Real.log_exp _)) hc
  rw [show c * (-1 / c) = -1 by field_simp [hc.ne']] at hprod; dsimp [c] at hprod; linarith

/-- On `threeArmBernoulliBandit` ($B = 3$, $\alpha = 2$), every sample path uses at least $2$
samples under `SE` and `ICQ-SE`, whereas as $\delta \to 0^+$ both unedited $\sqrt{4K\delta}$ sums
(`analysis.tex:6,93`) and every $\log_\alpha(\cdot)$ argument (`analysis.tex:97,101`) are $< 0$. -/
theorem errata_unedited_sqrt_delta_counterexample :
    (∀ (δ : ℝ) (ω : ThreeArmSampleSpace),
      (2 : ℕ∞) ≤ seSampleComplexity threeArmBernoulliBandit.reward (1 / 2) (expBatch 2) δ ω ∧
        (2 : ℕ∞) ≤ icqSampleComplexity threeArmBernoulliBandit.reward threeArmInitGuess
          0 1 3 (1 / 2) (expBatch 2) δ ω) ∧
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      uneditedSeSampleFormula 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap δ < 0 ∧
      uneditedIcqSampleFormula 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap δ < 0 ∧
      ∀ j ∈ (Finset.univ.erase (0 : Fin 3)),
        410 * (2 : ℝ) * (icqInflationFactor 3 2) ^ 2 * (1 / 2 : ℝ) ^ 2 /
          (threeArmBernoulliBandit.suboptimalityGap j) ^ 2 *
          Real.log (256 * (icqInflationFactor 3 2) ^ 2 * (1 / 2 : ℝ) ^ 2 *
            Real.sqrt (4 * (3 : ℝ) * δ) /
            (threeArmBernoulliBandit.suboptimalityGap j) ^ 2) + 1 < 0) := by
  refine ⟨fun δ ω ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [seSampleComplexity_def]; dsimp only; split_ifs with htop
    · exact le_top
    · have hle := Finset.single_le_sum (f := fun r ↦
          (seActiveSet threeArmBernoulliBandit.reward (1 / 2) (expBatch 2) δ (r - 1) ω).card *
            expBatch 2 r) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨le_rfl, one_le_toNat_seStopRound htop⟩)
      simp only [Nat.sub_self, seActiveSet_zero, Finset.card_univ, Fintype.card_fin,
        expBatch_one] at hle; exact_mod_cast (by omega : 2 ≤ _)
  · rw [icqSampleComplexity_def]; dsimp only; split_ifs with htop
    · exact le_top
    · have hle := Finset.single_le_sum (f := fun r ↦
          (icqActiveSet threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2) (expBatch 2)
            δ (r - 1) ω).card * expBatch 2 r) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨le_rfl, one_le_toNat_icqStopRound htop⟩)
      simp only [Nat.sub_self, icqActiveSet_zero, Finset.card_univ, Fintype.card_fin,
        expBatch_one] at hle; exact_mod_cast (by omega : 2 ≤ _)
  · have hc : 0 < icqInflationFactor 3 2 :=
      zero_lt_one.trans (one_lt_icqInflationFactor (by norm_num))
    have hg1 : 0 < (threeArmBernoulliBandit.suboptimalityGap 1) ^ 2 := by norm_num
    have hg2 : 0 < (threeArmBernoulliBandit.suboptimalityGap 2) ^ 2 := by norm_num
    let A_se : ℝ := 102 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2; let B_se : ℝ := 64 * (1 / 2 : ℝ) ^ 2
    let c2 : ℝ := (icqInflationFactor 3 2) ^ 2 * (1 / 2 : ℝ) ^ 2
    let A_icq : ℝ := 410 * (2 : ℝ) * c2; let B_icq : ℝ := 256 * c2
    filter_upwards [unedited_arm_neg_eventually A_se B_se (by positivity) (by positivity) hg1,
      unedited_arm_neg_eventually A_se B_se (by positivity) (by positivity) hg2,
      unedited_arm_neg_eventually A_icq B_icq (by positivity) (by positivity) hg1,
      unedited_arm_neg_eventually A_icq B_icq (by positivity) (by positivity) hg2] with
      δ hs1 hs2 hi1 hi2
    dsimp [A_se, B_se, A_icq, B_icq, c2] at hs1 hs2 hi1 hi2; simp only [mul_assoc] at hi1 hi2 ⊢
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · rw [uneditedSeSampleFormula_def, herase, Finset.sum_pair (by decide)]; push_cast; linarith
    · rw [uneditedIcqSampleFormula_def, herase, Finset.sum_pair (by decide)]
      push_cast; simp only [mul_assoc]; linarith
    · rw [herase, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption

/-- Exact algebraic identity and inequality correcting `sections/appendix.tex:156,171-172`: for
$a_p = \Delta^2 / (256 c^2 \sigma^2)$ and $b_p = \ln(4K / \delta) / 2$ with $\Delta, c, \sigma > 0$,
$K \ge 1$, and $\delta \in (0, 1)$, $b_p - \ln a_p = \ln(256 c^2 \sigma^2 \sqrt{4K / \delta} /
\Delta^2)$ and differs strictly from $\ln(256 c^2 \sigma^2 \sqrt{4K\delta} / \Delta^2)$. -/
theorem errata_appendix_log_ratio_correction {K : ℕ} {Δ c σ δ : ℝ}
    (hK : 0 < K) (hΔ : 0 < Δ) (hc : 0 < c) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let a_p := Δ ^ 2 / (256 * c ^ 2 * σ ^ 2); let b_p := Real.log (4 * (K : ℝ) / δ) / 2
    b_p - Real.log a_p = Real.log (256 * c ^ 2 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) ∧
    b_p - Real.log a_p ≠ Real.log (256 * c ^ 2 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) * δ) / Δ ^ 2) := by
  intro a_p b_p; have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hbp : b_p = Real.log (Real.sqrt (4 * (K : ℝ) / δ)) := (Real.log_sqrt (by positivity)).symm
  have hloga : -Real.log a_p = Real.log (256 * c ^ 2 * σ ^ 2 / Δ ^ 2) := by
    dsimp [a_p]; rw [← Real.log_inv, inv_div]
  have heq : b_p - Real.log a_p =
      Real.log (256 * c ^ 2 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) := by
    rw [sub_eq_add_neg, hbp, hloga,
      ← Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity)]; congr 1; ring
  refine ⟨heq, heq ▸ (Real.log_lt_log (by positivity) ?_).ne'⟩
  have hmul_lt : 4 * (K : ℝ) * δ < 4 * (K : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]; linarith [mul_lt_mul_of_pos_left (by nlinarith : δ * δ < 1)
      (by positivity : 0 < 4 * (K : ℝ))]
  have := Real.sqrt_lt_sqrt (by positivity) hmul_lt; gcongr

/-- Concrete joint instantiation of the asymptotic sample, round, and bit complexity guarantees of
both `SE` and `ICQ-SE` ($B = 3$, $\alpha = 2$) on the non-degenerate $3$-arm Bernoulli +
$\mathrm{Uniform}([0, 1])$ product bandit `threeArmBernoulliBandit`. -/
theorem threeArmBernoulliBandit_complexity_isBigO :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 - δ ≤ threeArmMeasure.real {ω |
      seStopRound threeArmBernoulliBandit.reward (1 / 2) (expBatch 2) δ ω ≠ ⊤ ∧
      seRecommendedArm threeArmBernoulliBandit.reward (1 / 2) (expBatch 2) δ ω = 0 ∧
      ((seSampleComplexity threeArmBernoulliBandit.reward (1 / 2) (expBatch 2) δ ω).toNat : ℝ) ≤
        seSampleUpperBound 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap δ}) ∧
    (seSampleUpperBound 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap =O[𝓝[>] (0 : ℝ)]
      seSampleBench 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap) ∧
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 - δ ≤ threeArmMeasure.real {ω |
      icqStopRound threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
        (expBatch 2) δ ω ≠ ⊤ ∧
      icqRecommendedArm threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
        (expBatch 2) δ ω = 0 ∧
      ((icqSampleComplexity threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
        (expBatch 2) δ ω).toNat : ℝ) ≤
        icqSampleUpperBound 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap δ ∧
      ((icqStopRound threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
        (expBatch 2) δ ω).toNat : ℝ) ≤
        icqRoundUpperBound 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap δ ∧
      ((icqBitComplexity threeArmBernoulliBandit.reward threeArmInitGuess 0 1 3 (1 / 2)
        (expBatch 2) δ ω).toNat : ℝ) ≤
        icqBitUpperBound 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap δ}) ∧
    (icqSampleUpperBound 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap =O[𝓝[>] (0 : ℝ)]
      icqSampleBench 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap) ∧
    (icqRoundUpperBound 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap =O[𝓝[>] (0 : ℝ)]
      icqRoundBench 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap) ∧
    (icqBitUpperBound 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap =O[𝓝[>] (0 : ℝ)]
      icqBitBench 3 2 3 (1 / 2) threeArmBernoulliBandit.suboptimalityGap) := by
  obtain ⟨hse_ev, hse_O⟩ := se_sampleComplexity_isBigO threeArmBernoulliBandit
    (by decide) (by decide : 1 < 2) (by norm_num) threeArmBernoulliBandit_unique_best
  obtain ⟨hicq_ev, hicq_sO, hicq_rO, hicq_bO⟩ := icqSE_complexity_isBigO threeArmBernoulliBandit
    (by decide) (by decide : 1 ≤ 3) (by decide : 1 < 2) (by decide : 2 < 2 ^ (2 * 3))
    (by norm_num) threeArmInitGuess_mem_Icc threeArmBernoulliBandit_unique_best
  exact ⟨hse_ev, hse_O, hicq_ev, hicq_sO, hicq_rO, hicq_bO⟩

end Papers.arxiv_2305_00528
