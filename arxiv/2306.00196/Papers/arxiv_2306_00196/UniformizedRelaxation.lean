module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v3), https://arxiv.org/abs/2306.00196v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2306_00196.SingleArmRelaxation

/-!
# Continuous-Time Restless Bandits: Uniformization, Rate-Independent Unichain MDPs, and `LP-CT`

This module formalizes the continuous-time restless bandit (`CTRB`) single-arm and $N$-arm problem
setup, Poisson uniformization bridges to `Matrix.IsMarkovGenerator` and `Matrix.uniformizedChain`,
rate-independent continuous-time unichain policies and Markov decision processes, and the
single-armed continuous-time linear programming relaxation (`LP-CT`, Eq. (LP-CT))
from Section 5 of `arXiv:2306.00196v3`:

1. **Continuous-time MDP rate kernels and generator uniformization**: `ctExitRate`,
   `IsCTMDPRateKernel`, `maxExitRate`, `ctActionGenerator`, `ctPolicyGenerator`,
   `isCTMDPRateKernel_iff_forall_isMarkovGenerator`, `isMarkovGenerator_ctPolicyGenerator`,
   `departureRate_ctPolicyGenerator_le_maxExitRate`, `uniformizedKernel`,
   `IsCTMDPRateKernel.matrix_of_uniformizedKernel_eq_uniformizedChain`,
   `mdpPolicyTransitionMatrix_uniformizedKernel_eq_uniformizedChain`,
   `IsCTMDPRateKernel.isMDPTransitionKernel_uniformizedKernel`, and `uniformizedKernel_self_pos`.
2. **Rate-independent continuous-time unichain policies and MDPs**: `IsCTUnichainPolicy`,
   `isCTUnichainPolicy_iff_isUnichain_uniformized`, `ctCanonicalRate`, `ctPolicyStationary`,
   `ctPolicyStationary_eq_policyStationary`, `ctUniqueClosedClass`, `ctPolicyStateActionOccupancy`,
   `ctSingleArmAverageReward`, `ctSingleArmActiveRate`, `IsCTUnichainMDP`,
   `isCTUnichainMDP_iff_isUnichainMDP_uniformizedKernel`, `IsCTUnichainMDP.isCTUnichainPolicy`, and
   `nonempty_inter_ctUniqueClosedClass_of_isCTUnichainMDP`.
3. **Continuous-time single-armed LP relaxation (Eq. (LP-CT)) and $N$-arm bound**:
   `IsCTSingleArmLPFeasible`, `isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel`,
   `IsCTSingleArmLPOptimal`, `ctPolicyStationary_inducedSingleArmPolicy`,
   `ctSingleArmAverageReward_inducedSingleArmPolicy`,
   `ctSingleArmActiveRate_inducedSingleArmPolicy`, `IsCTNArmStationaryJointDist`,
   `isCTSingleArmLPFeasible_empiricalArmOccupancy`, and
   `nArmAverageReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal`.

## Main declarations

* `Papers.arxiv_2306_00196.ctExitRate`, `Papers.arxiv_2306_00196.IsCTMDPRateKernel`,
  `Papers.arxiv_2306_00196.maxExitRate`, `Papers.arxiv_2306_00196.ctActionGenerator`,
  `Papers.arxiv_2306_00196.ctPolicyGenerator`,
  `Papers.arxiv_2306_00196.isCTMDPRateKernel_iff_forall_isMarkovGenerator`,
  `Papers.arxiv_2306_00196.isMarkovGenerator_ctPolicyGenerator`,
  `Papers.arxiv_2306_00196.departureRate_ctPolicyGenerator_le_maxExitRate`
* `Papers.arxiv_2306_00196.uniformizedKernel`,
  `Papers.arxiv_2306_00196.IsCTMDPRateKernel.matrix_of_uniformizedKernel_eq_uniformizedChain`,
  `Papers.arxiv_2306_00196.mdpPolicyTransitionMatrix_uniformizedKernel_eq_uniformizedChain`,
  `Papers.arxiv_2306_00196.IsCTMDPRateKernel.isMDPTransitionKernel_uniformizedKernel`,
  `Papers.arxiv_2306_00196.uniformizedKernel_self_pos`
* `Papers.arxiv_2306_00196.IsCTUnichainPolicy`,
  `Papers.arxiv_2306_00196.isCTUnichainPolicy_iff_isUnichain_uniformized`,
  `Papers.arxiv_2306_00196.ctCanonicalRate`, `Papers.arxiv_2306_00196.ctPolicyStationary`,
  `Papers.arxiv_2306_00196.ctPolicyStationary_eq_policyStationary`,
  `Papers.arxiv_2306_00196.ctUniqueClosedClass`,
  `Papers.arxiv_2306_00196.ctSingleArmAverageReward`,
  `Papers.arxiv_2306_00196.ctSingleArmActiveRate`, `Papers.arxiv_2306_00196.IsCTUnichainMDP`,
  `Papers.arxiv_2306_00196.isCTUnichainMDP_iff_isUnichainMDP_uniformizedKernel`,
  `Papers.arxiv_2306_00196.IsCTUnichainMDP.isCTUnichainPolicy`
* `Papers.arxiv_2306_00196.IsCTSingleArmLPFeasible`,
  `Papers.arxiv_2306_00196.isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel`,
  `Papers.arxiv_2306_00196.IsCTSingleArmLPOptimal`,
  `Papers.arxiv_2306_00196.ctPolicyStationary_inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.ctSingleArmAverageReward_inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.ctSingleArmActiveRate_inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.IsCTNArmStationaryJointDist`,
  `Papers.arxiv_2306_00196.isCTSingleArmLPFeasible_empiricalArmOccupancy`,
  `Papers.arxiv_2306_00196.nArmAverageReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal`,
  `Papers.arxiv_2306_00196.ctTimeAvgDist`,
  `Papers.arxiv_2306_00196.nArmCTFiniteHorizonAvgReward`,
  `Papers.arxiv_2306_00196.IsCTNArmTrajectoryDist`,
  `Papers.arxiv_2306_00196.isCTNArmTrajectoryDist_const`,
  `Papers.arxiv_2306_00196.eventually_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_add`,
  and `tendsto_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`:
  Section 5, Eq. (14),
  Eq. (15), Eq. (LP-CT),
  Eq. (16), Eq. (17),
  Eq. (18).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Continuous-Time MDP Rate Kernels, Markov Generators, and Uniformization -/

section CTMDPRateKernel
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Total outgoing transition rate $G(s, a) = \sum_{s' \neq s} G(s, a, s')$ from state `s` under
action `a`. -/
@[expose]
def ctExitRate (G : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2) : ℝ :=
  ∑ s' ∈ Finset.univ.erase s, G s a s'

lemma ctExitRate_def (G : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2) :
    ctExitRate G s a = ∑ s' ∈ Finset.univ.erase s, G s a s' := rfl

@[simp, grind =]
lemma ctExitRate_apply (G : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2) :
    ctExitRate G s a = ∑ s' ∈ Finset.univ.erase s, G s a s' := rfl

/-- Predicate characterizing a continuous-time single-arm MDP transition rate kernel
$G = \{G(s, a, s')\}_{s, s' \in \mathbb{S}, a \in \{0, 1\}}$ with nonnegative off-diagonal rates
and conservative diagonal $G(s, a, s) = -\sum_{s' \neq s} G(s, a, s')$. -/
@[expose]
def IsCTMDPRateKernel (G : S → Fin 2 → S → ℝ) : Prop :=
  (∀ s a s', s' ≠ s → 0 ≤ G s a s') ∧ (∀ s a, G s a s = -∑ s' ∈ Finset.univ.erase s, G s a s')

lemma isCTMDPRateKernel_def (G : S → Fin 2 → S → ℝ) :
    IsCTMDPRateKernel G =
      ((∀ s a s', s' ≠ s → 0 ≤ G s a s') ∧
        (∀ s a, G s a s = -∑ s' ∈ Finset.univ.erase s, G s a s')) := rfl

@[simp, grind =]
lemma isCTMDPRateKernel_iff (G : S → Fin 2 → S → ℝ) :
    IsCTMDPRateKernel G ↔
      (∀ s a s', s' ≠ s → 0 ≤ G s a s') ∧
        (∀ s a, G s a s = -∑ s' ∈ Finset.univ.erase s, G s a s') := Iff.rfl

lemma IsCTMDPRateKernel.nonneg_of_ne {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) {s' : S} (hne : s' ≠ s) : 0 ≤ G s a s' :=
  hG.1 s a s' hne

lemma IsCTMDPRateKernel.diag_eq_neg_ctExitRate {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) : G s a s = -ctExitRate G s a :=
  hG.2 s a

/-- For any continuous-time MDP rate kernel `G`, the exit rate `ctExitRate G s a` is nonnegative. -/
theorem IsCTMDPRateKernel.ctExitRate_nonneg {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) : 0 ≤ ctExitRate G s a := by
  rw [ctExitRate_apply]
  exact Finset.sum_nonneg fun s' hs' ↦ hG.nonneg_of_ne s a (Finset.ne_of_mem_erase hs')

/-- Every off-diagonal rate `G s a s'` (`s' ≠ s`) is bounded above by `ctExitRate G s a`. -/
theorem IsCTMDPRateKernel.le_ctExitRate_of_ne {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) {s' : S} (hne : s' ≠ s) : G s a s' ≤ ctExitRate G s a := by
  rw [ctExitRate_apply]
  exact Finset.single_le_sum (fun u hu ↦ hG.nonneg_of_ne s a (Finset.ne_of_mem_erase hu))
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s'⟩)

/-- Row-sum conservation $\sum_{s' \in \mathbb{S}} G(s, a, s') = 0$ for a continuous-time MDP rate
kernel `G`. -/
theorem IsCTMDPRateKernel.sum_eq_zero {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) : ∑ s' : S, G s a s' = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun s' ↦ G s a s') (Finset.mem_univ s),
    hG.diag_eq_neg_ctExitRate s a, ctExitRate_apply, neg_add_cancel]

/-- Maximum single-arm exit transition rate $g_{\max} = \max_{s \in \mathbb{S}, a \in \{0, 1\}}
G(s, a)$, defined via the `ℝ≥0` finite supremum over `S × Fin 2`. -/
@[expose]
noncomputable def maxExitRate (G : S → Fin 2 → S → ℝ) : ℝ :=
  ((Finset.univ.sup (fun sa : S × Fin 2 ↦ Real.toNNReal (ctExitRate G sa.1 sa.2)) : NNReal) : ℝ)

lemma maxExitRate_def (G : S → Fin 2 → S → ℝ) : maxExitRate G =
    ((Finset.univ.sup (fun sa : S × Fin 2 ↦ Real.toNNReal (ctExitRate G sa.1 sa.2)) : NNReal) :
      ℝ) := rfl

/-- `maxExitRate G` is always nonnegative. -/
theorem maxExitRate_nonneg (G : S → Fin 2 → S → ℝ) : 0 ≤ maxExitRate G := by
  rw [maxExitRate_def]; exact NNReal.coe_nonneg _

/-- Every single-arm exit rate `ctExitRate G s a` is bounded above by `maxExitRate G`. -/
theorem ctExitRate_le_maxExitRate (G : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2) :
    ctExitRate G s a ≤ maxExitRate G := by
  rw [maxExitRate_def]
  exact (Real.le_coe_toNNReal (ctExitRate G s a)).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun sa : S × Fin 2 ↦ Real.toNNReal (ctExitRate G sa.1 sa.2))
      (Finset.mem_univ (s, a))))

/-- Every off-diagonal transition rate `G s a s'` (`s' ≠ s`) is at most `maxExitRate G`. -/
theorem IsCTMDPRateKernel.le_maxExitRate_of_ne {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) {s' : S} (hne : s' ≠ s) : G s a s' ≤ maxExitRate G :=
  (hG.le_ctExitRate_of_ne s a hne).trans (ctExitRate_le_maxExitRate G s a)

/-- On a nonempty finite state space `S`, `maxExitRate G` for a continuous-time MDP rate kernel `G`
coincides with the nonempty finite maximum `Finset.univ.sup'` of `ctExitRate G sa.1 sa.2`. -/
theorem IsCTMDPRateKernel.maxExitRate_eq_sup' [Nonempty S] {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) : maxExitRate G =
      Finset.univ.sup' Finset.univ_nonempty (fun sa : S × Fin 2 ↦ ctExitRate G sa.1 sa.2) := by
  apply le_antisymm
  · rw [maxExitRate_def]
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun sa : S × Fin 2 ↦ ctExitRate G sa.1 sa.2) :=
      (hG.ctExitRate_nonneg s₀ 0).trans
        (Finset.le_sup' (f := fun sa : S × Fin 2 ↦ ctExitRate G sa.1 sa.2)
          (Finset.mem_univ (s₀, 0)))
    have hsup : Finset.univ.sup (fun sa : S × Fin 2 ↦ Real.toNNReal (ctExitRate G sa.1 sa.2)) ≤
        Real.toNNReal (Finset.univ.sup' Finset.univ_nonempty
          (fun sa : S × Fin 2 ↦ ctExitRate G sa.1 sa.2)) := by
      refine Finset.sup_le fun sa hsa ↦ Real.toNNReal_le_toNNReal ?_
      exact Finset.le_sup' (f := fun sa : S × Fin 2 ↦ ctExitRate G sa.1 sa.2) hsa
    exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ hnn)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ ctExitRate_le_maxExitRate G sa.1 sa.2
end CTMDPRateKernel

section CTGenerators
variable {S : Type*}

/-- Action-fixed generator matrix $Q_a(s, s') = G(s, a, s')$ for action `a : Fin 2`. -/
@[expose]
def ctActionGenerator (G : S → Fin 2 → S → ℝ) (a : Fin 2) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ G s a s'

lemma ctActionGenerator_def (G : S → Fin 2 → S → ℝ) (a : Fin 2) :
    ctActionGenerator G a = Matrix.of fun s s' ↦ G s a s' := rfl

@[simp, grind =]
lemma ctActionGenerator_apply (G : S → Fin 2 → S → ℝ) (a : Fin 2) (s s' : S) :
    ctActionGenerator G a s s' = G s a s' := rfl

/-- Single-arm continuous-time generator matrix $G^{\bar{\pi}}(s, s') = \sum_{a \in \{0, 1\}}
G(s, a, s') \bar{\pi}(a \mid s)$ induced by a policy `π : Matrix S (Fin 2) ℝ`. -/
@[expose]
def ctPolicyGenerator (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : Fin 2, G s a s' * π s a

lemma ctPolicyGenerator_def (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    ctPolicyGenerator G π = Matrix.of fun s s' ↦ ∑ a : Fin 2, G s a s' * π s a := rfl

@[simp, grind =]
lemma ctPolicyGenerator_apply (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (s s' : S) :
    ctPolicyGenerator G π s s' = ∑ a : Fin 2, G s a s' * π s a := rfl

/-- Evaluation of `ctPolicyGenerator` on a deterministic decision rule `d : S → Fin 2`. -/
theorem ctPolicyGenerator_deterministicPolicyMatrix (G : S → Fin 2 → S → ℝ) (d : S → Fin 2) :
    ctPolicyGenerator G (deterministicPolicyMatrix d) = Matrix.of fun s s' ↦ G s (d s) s' := by
  ext s s'
  rw [ctPolicyGenerator_apply, Matrix.of_apply, Finset.sum_eq_single (d s)]
  · simp
  · intro b _ hb; simp [deterministicPolicyMatrix_apply, Ne.symm hb]
  · intro hd; exact (hd (Finset.mem_univ _)).elim

/-- Under the constant policy selecting `a` in every state, `ctPolicyGenerator` equals
`ctActionGenerator G a`. -/
theorem ctPolicyGenerator_const_action (G : S → Fin 2 → S → ℝ) (a : Fin 2) :
    ctPolicyGenerator G (deterministicPolicyMatrix fun _ ↦ a) = ctActionGenerator G a :=
  ctPolicyGenerator_deterministicPolicyMatrix G fun _ ↦ a
end CTGenerators

section CTGeneratorBridges
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `Matrix.departureRate` of `ctActionGenerator G a` equals `ctExitRate G s a`. -/
@[simp, grind =]
theorem departureRate_ctActionGenerator (G : S → Fin 2 → S → ℝ) (a : Fin 2) (s : S) :
    Matrix.departureRate (ctActionGenerator G a) s = ctExitRate G s a := rfl

/-- Characterization of `IsCTMDPRateKernel G` via `Matrix.IsMarkovGenerator` on both action
generators `ctActionGenerator G a`. -/
theorem isCTMDPRateKernel_iff_forall_isMarkovGenerator (G : S → Fin 2 → S → ℝ) :
    IsCTMDPRateKernel G ↔ ∀ a : Fin 2, (ctActionGenerator G a).IsMarkovGenerator := by
  constructor
  · intro hG a
    rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    exact ⟨fun s s' hne ↦ hG.nonneg_of_ne s a hne.symm, fun s ↦ hG.sum_eq_zero s a⟩
  · intro h
    rw [isCTMDPRateKernel_iff]
    refine ⟨fun s a s' hne ↦ (h a).offDiag hne.symm, fun s a ↦ ?_⟩
    simpa only [ctActionGenerator_apply, departureRate_ctActionGenerator, ctExitRate_apply] using
      (h a).diag_eq_neg_departureRate s

/-- Every action generator `ctActionGenerator G a` of a continuous-time MDP rate kernel `G` is a
Markov generator. -/
theorem IsCTMDPRateKernel.isMarkovGenerator_ctActionGenerator {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (a : Fin 2) : (ctActionGenerator G a).IsMarkovGenerator :=
  (isCTMDPRateKernel_iff_forall_isMarkovGenerator G).mp hG a

/-- For any continuous-time MDP rate kernel `G` and row-stochastic policy `π`,
`ctPolicyGenerator G π` is a Markov generator. -/
theorem isMarkovGenerator_ctPolicyGenerator {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) :
    (ctPolicyGenerator G π).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun s s' hne ↦ ?_, fun s ↦ ?_⟩
  · rw [ctPolicyGenerator_apply]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hG.nonneg_of_ne s a hne.symm) (hπ.nonneg s a)
  · simp_rw [ctPolicyGenerator_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hG.sum_eq_zero s, zero_mul, Finset.sum_const_zero]

/-- The departure rate of `ctPolicyGenerator G π` at state `s` is the policy-weighted exit rate
`∑ a, ctExitRate G s a * π s a`. -/
theorem departureRate_ctPolicyGenerator_eq (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (s : S) : Matrix.departureRate (ctPolicyGenerator G π) s =
      ∑ a : Fin 2, ctExitRate G s a * π s a := by
  simp_rw [Matrix.departureRate_def, ctPolicyGenerator_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm

/-- For any row-stochastic policy `π`, the departure rate of `ctPolicyGenerator G π` at every state
is bounded above by `maxExitRate G`. -/
theorem departureRate_ctPolicyGenerator_le_maxExitRate (G : S → Fin 2 → S → ℝ)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    Matrix.departureRate (ctPolicyGenerator G π) s ≤ maxExitRate G := by
  rw [departureRate_ctPolicyGenerator_eq]
  calc ∑ a : Fin 2, ctExitRate G s a * π s a
      ≤ ∑ a : Fin 2, maxExitRate G * π s a :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (ctExitRate_le_maxExitRate G s a) (hπ.nonneg s a)
    _ = maxExitRate G * ∑ a : Fin 2, π s a := (Finset.mul_sum _ _ _).symm
    _ = maxExitRate G := by rw [hπ.row_sum s, mul_one]

/-- Uniformized discrete-time MDP transition kernel $P_\gamma(s, a, s') = \mathbf{1}_{\{s' = s\}}
+ G(s, a, s') / \gamma$ at clock rate `γ : ℝ`. -/
@[expose]
noncomputable def uniformizedKernel (G : S → Fin 2 → S → ℝ) (γ : ℝ)
    (s : S) (a : Fin 2) (s' : S) : ℝ :=
  if s' = s then 1 - ctExitRate G s a / γ else G s a s' / γ

lemma uniformizedKernel_def (G : S → Fin 2 → S → ℝ) (γ : ℝ) : uniformizedKernel G γ =
    fun s a s' ↦ if s' = s then 1 - ctExitRate G s a / γ else G s a s' / γ := rfl

@[simp, grind =]
lemma uniformizedKernel_apply (G : S → Fin 2 → S → ℝ) (γ : ℝ) (s : S) (a : Fin 2) (s' : S) :
    uniformizedKernel G γ s a s' = if s' = s then 1 - ctExitRate G s a / γ else G s a s' / γ := rfl

/-- Unified additive representation $P_\gamma(s, a, s') = \mathbf{1}_{\{s' = s\}} + G(s, a, s') /
\gamma$ valid for all states `s, s' : S`, action `a : Fin 2`, and rate `γ : ℝ`. -/
theorem IsCTMDPRateKernel.uniformizedKernel_eq_ite_add_div {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (γ : ℝ) (s : S) (a : Fin 2) (s' : S) :
    uniformizedKernel G γ s a s' = (if s' = s then 1 else 0) + G s a s' / γ := by
  rw [uniformizedKernel_apply]
  rcases eq_or_ne s' s with rfl | h
  · simp only [↓reduceIte, hG.diag_eq_neg_ctExitRate s' a]; ring
  · simp [h]

/-- Entrywise identification of `uniformizedKernel G γ s a s'` with
`Matrix.uniformizedChain (ctActionGenerator G a) γ s s'`. -/
theorem IsCTMDPRateKernel.uniformizedKernel_eq_uniformizedChain_apply {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (γ : ℝ) (s : S) (a : Fin 2) (s' : S) :
    uniformizedKernel G γ s a s' = Matrix.uniformizedChain (ctActionGenerator G a) γ s s' := by
  rw [hG.uniformizedKernel_eq_ite_add_div, Matrix.uniformizedChain_apply, Matrix.one_apply,
    ctActionGenerator_apply, div_eq_inv_mul]
  rcases eq_or_ne s s' with rfl | h
  · simp
  · simp [h, Ne.symm h]

/-- Action-wise matrix bridge between `uniformizedKernel G γ` and
`Matrix.uniformizedChain (ctActionGenerator G a) γ`. -/
theorem IsCTMDPRateKernel.matrix_of_uniformizedKernel_eq_uniformizedChain {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (γ : ℝ) (a : Fin 2) :
    Matrix.of (fun s s' ↦ uniformizedKernel G γ s a s') =
      Matrix.uniformizedChain (ctActionGenerator G a) γ := by
  ext s s'; exact hG.uniformizedKernel_eq_uniformizedChain_apply γ s a s'

/-- Policy transition matrix bridge: for any continuous-time MDP rate kernel `G` and row-stochastic
policy `π`, `mdpPolicyTransitionMatrix (uniformizedKernel G γ) π` coincides with
`Matrix.uniformizedChain (ctPolicyGenerator G π) γ` for every `γ : ℝ`. -/
theorem mdpPolicyTransitionMatrix_uniformizedKernel_eq_uniformizedChain {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (γ : ℝ) :
    mdpPolicyTransitionMatrix (uniformizedKernel G γ) π =
      Matrix.uniformizedChain (ctPolicyGenerator G π) γ := by
  ext s s'
  rw [mdpPolicyTransitionMatrix_apply, Matrix.uniformizedChain_apply, ctPolicyGenerator_apply]
  simp_rw [hG.uniformizedKernel_eq_uniformizedChain_apply, Matrix.uniformizedChain_apply,
    ctActionGenerator_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hπ.row_sum s,
    mul_one]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _

/-- Whenever `0 < γ` and `maxExitRate G ≤ γ`, `uniformizedKernel G γ` is a discrete-time MDP
transition kernel. -/
theorem IsCTMDPRateKernel.isMDPTransitionKernel_uniformizedKernel {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ) :
    IsMDPTransitionKernel (uniformizedKernel G γ) := by
  rw [isMDPTransitionKernel_iff]
  intro a
  have hStoch : IsStochasticMatrix (Matrix.uniformizedChain (ctActionGenerator G a) γ) :=
    Matrix.isStochasticMatrix_uniformizedChain (hG.isMarkovGenerator_ctActionGenerator a) hγ_pos
      fun s ↦ (departureRate_ctActionGenerator G a s).trans_le
        ((ctExitRate_le_maxExitRate G s a).trans hγ)
  simp_rw [hG.uniformizedKernel_eq_uniformizedChain_apply]
  exact ⟨hStoch.nonneg, hStoch.row_sum⟩

/-- Whenever `0 < γ` and `maxExitRate G < γ`, every state and action has a strictly positive
self-loop transition probability under `uniformizedKernel G γ`. -/
theorem uniformizedKernel_self_pos (G : S → Fin 2 → S → ℝ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : maxExitRate G < γ) (s : S) (a : Fin 2) : 0 < uniformizedKernel G γ s a s := by
  simp only [uniformizedKernel_apply, ↓reduceIte, sub_pos, div_lt_one hγ_pos]
  exact (ctExitRate_le_maxExitRate G s a).trans_lt hγ_lt
end CTGeneratorBridges

/-! ### Part 2: Rate-Independent Continuous-Time Unichain Policies and MDPs -/

section CTUnichainPolicyDefs
variable {S : Type*} [Fintype S]

/-- Rate-independent continuous-time unichain property of a policy `π` under rate kernel `G`:
`ctPolicyGenerator G π` is a Markov generator possessing a unique stationary probability
distribution `ν` (`ν ᵥ* ctPolicyGenerator G π = 0`). -/
@[expose]
def IsCTUnichainPolicy (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) : Prop :=
  (ctPolicyGenerator G π).IsMarkovGenerator ∧
    ∃! ν : S → ℝ, IsProbDist ν ∧ ν ᵥ* ctPolicyGenerator G π = 0

lemma isCTUnichainPolicy_def (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    IsCTUnichainPolicy G π =
      ((ctPolicyGenerator G π).IsMarkovGenerator ∧
        ∃! ν : S → ℝ, IsProbDist ν ∧ ν ᵥ* ctPolicyGenerator G π = 0) := rfl

@[simp, grind =]
lemma isCTUnichainPolicy_iff (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    IsCTUnichainPolicy G π ↔
      (ctPolicyGenerator G π).IsMarkovGenerator ∧
        ∃! ν : S → ℝ, IsProbDist ν ∧ ν ᵥ* ctPolicyGenerator G π = 0 := Iff.rfl

lemma IsCTUnichainPolicy.isMarkovGenerator {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : (ctPolicyGenerator G π).IsMarkovGenerator := hUπ.1

lemma IsCTUnichainPolicy.existsUnique_stationary {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) :
    ∃! ν : S → ℝ, IsProbDist ν ∧ ν ᵥ* ctPolicyGenerator G π = 0 := hUπ.2

/-- Any continuous-time unichain policy lives on a nonempty state space `S`. -/
theorem IsCTUnichainPolicy.nonempty_state {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : Nonempty S := by
  obtain ⟨ν, ⟨hν, -⟩, -⟩ := hUπ.2
  by_contra hEmpty
  have : IsEmpty S := not_nonempty_iff.mp hEmpty
  have h0 : ∑ s : S, ν s = 0 := Finset.sum_of_isEmpty _
  linarith [hν.sum_eq_one]

/-- Unique stationary state distribution $\nu^{\bar{\pi}}$ of a continuous-time unichain policy
`π`. -/
@[expose]
noncomputable def ctPolicyStationary {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : S → ℝ :=
  hUπ.existsUnique_stationary.choose

lemma ctPolicyStationary_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) :
    ctPolicyStationary hUπ = hUπ.existsUnique_stationary.choose := rfl

/-- `ctPolicyStationary hUπ` is a probability distribution on `S`. -/
theorem isProbDist_ctPolicyStationary {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : IsProbDist (ctPolicyStationary hUπ) :=
  hUπ.existsUnique_stationary.choose_spec.1.1

/-- `ctPolicyStationary hUπ` satisfies generator balance `ν ᵥ* ctPolicyGenerator G π = 0`. -/
theorem vecMul_ctPolicyGenerator_ctPolicyStationary {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : ctPolicyStationary hUπ ᵥ* ctPolicyGenerator G π = 0 :=
  hUπ.existsUnique_stationary.choose_spec.1.2

/-- Any probability distribution `ν` satisfying `ν ᵥ* ctPolicyGenerator G π = 0` equals
`ctPolicyStationary hUπ`. -/
theorem eq_ctPolicyStationary {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) {ν : S → ℝ} (hν : IsProbDist ν)
    (hstat : ν ᵥ* ctPolicyGenerator G π = 0) : ν = ctPolicyStationary hUπ :=
  hUπ.existsUnique_stationary.choose_spec.2 ν ⟨hν, hstat⟩

/-- Rate-independent recurrent class (positive stationary support) of a continuous-time unichain
policy `π`. -/
@[expose]
def ctUniqueClosedClass {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : Set S :=
  {s : S | 0 < ctPolicyStationary hUπ s}

lemma ctUniqueClosedClass_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) :
    ctUniqueClosedClass hUπ = {s : S | 0 < ctPolicyStationary hUπ s} := rfl

@[simp, grind =]
lemma mem_ctUniqueClosedClass_iff {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) (s : S) :
    s ∈ ctUniqueClosedClass hUπ ↔ 0 < ctPolicyStationary hUπ s := Iff.rfl

/-- The recurrent class `ctUniqueClosedClass hUπ` of any continuous-time unichain policy is
nonempty. -/
theorem nonempty_ctUniqueClosedClass {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : (ctUniqueClosedClass hUπ).Nonempty := by
  have hprob := isProbDist_ctPolicyStationary hUπ
  by_contra hEmpty
  have hzero : ∑ s : S, ctPolicyStationary hUπ s = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ le_antisymm ?_ (hprob.nonneg s)
    by_contra hlt
    exact hEmpty ⟨s, lt_of_not_ge hlt⟩
  linarith [hprob.sum_eq_one]

/-- Stationary state-action occupancy measure $y^{\bar{\pi}}(s, a) = \nu^{\bar{\pi}}(s)
\bar{\pi}(a \mid s)$ of a continuous-time unichain policy `π`. -/
@[expose]
noncomputable def ctPolicyStateActionOccupancy {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) (sa : S × Fin 2) : ℝ :=
  ctPolicyStationary hUπ sa.1 * π sa.1 sa.2

lemma ctPolicyStateActionOccupancy_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) :
    ctPolicyStateActionOccupancy hUπ = fun sa ↦ ctPolicyStationary hUπ sa.1 * π sa.1 sa.2 := rfl

@[simp, grind =]
lemma ctPolicyStateActionOccupancy_apply {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) (sa : S × Fin 2) :
    ctPolicyStateActionOccupancy hUπ sa = ctPolicyStationary hUπ sa.1 * π sa.1 sa.2 := rfl

/-- Long-run average reward $V_1^{\bar{\pi}} = \sum_{s, a} r(s, a) y^{\bar{\pi}}(s, a)$ of a
continuous-time unichain single-armed policy `π`. -/
@[expose]
noncomputable def ctSingleArmAverageReward (r : S → Fin 2 → ℝ) {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hUπ : IsCTUnichainPolicy G π) : ℝ :=
  ∑ s : S, ∑ a : Fin 2, r s a * ctPolicyStateActionOccupancy hUπ (s, a)

lemma ctSingleArmAverageReward_def (r : S → Fin 2 → ℝ) {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hUπ : IsCTUnichainPolicy G π) :
    ctSingleArmAverageReward r hUπ =
      ∑ s : S, ∑ a : Fin 2, r s a * ctPolicyStateActionOccupancy hUπ (s, a) := rfl

/-- Expansion of `ctSingleArmAverageReward` in terms of `ctPolicyStationary hUπ` and `π`. -/
theorem ctSingleArmAverageReward_eq_sum_stationary (r : S → Fin 2 → ℝ) {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hUπ : IsCTUnichainPolicy G π) :
    ctSingleArmAverageReward r hUπ =
      ∑ s : S, ctPolicyStationary hUπ s * ∑ a : Fin 2, π s a * r s a := by
  rw [ctSingleArmAverageReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [ctPolicyStateActionOccupancy_apply]; ring

/-- Stationary active-action fraction $\sum_{s \in \mathbb{S}} y^{\bar{\pi}}(s, 1)$ of a
continuous-time unichain single-armed policy `π`. -/
@[expose]
noncomputable def ctSingleArmActiveRate {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) : ℝ :=
  ∑ s : S, ctPolicyStateActionOccupancy hUπ (s, 1)

lemma ctSingleArmActiveRate_def {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hUπ : IsCTUnichainPolicy G π) :
    ctSingleArmActiveRate hUπ = ∑ s : S, ctPolicyStateActionOccupancy hUπ (s, 1) := rfl
end CTUnichainPolicyDefs

section CTUnichainPolicyAndMDP
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A state distribution `ν` is stationary for `mdpPolicyTransitionMatrix (uniformizedKernel G γ) π`
at any nonzero rate `γ ≠ 0` if and only if `ν ᵥ* ctPolicyGenerator G π = 0`. -/
theorem isStationaryMeasure_mdpPolicyTransitionMatrix_uniformizedKernel_iff
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {γ : ℝ} (hγ : γ ≠ 0) (ν : S → ℝ) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π) ν ↔
      ν ᵥ* ctPolicyGenerator G π = 0 := by
  rw [mdpPolicyTransitionMatrix_uniformizedKernel_eq_uniformizedChain hG hπ γ,
    Matrix.isStationaryMeasure_uniformizedChain_iff (ctPolicyGenerator G π) hγ ν]

/-- Equivalence between the rate-independent continuous-time unichain policy condition
`IsCTUnichainPolicy G π` and discrete-time unichainness of `uniformizedKernel G γ` at every valid
uniformization rate `γ > 0` with `maxExitRate G ≤ γ`. -/
theorem isCTUnichainPolicy_iff_isUnichain_uniformized {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ) :
    IsCTUnichainPolicy G π ↔ (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π).IsUnichain := by
  have hGen : (ctPolicyGenerator G π).IsMarkovGenerator := isMarkovGenerator_ctPolicyGenerator hG hπ
  have hStoch : IsStochasticMatrix (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π) :=
    isStochasticMatrix_mdpPolicyTransitionMatrix
      (hG.isMDPTransitionKernel_uniformizedKernel hγ_pos hγ) hπ
  rw [isCTUnichainPolicy_iff, Matrix.isUnichain_iff_existsUnique_stationary hStoch]
  simp_rw [isStationaryMeasure_mdpPolicyTransitionMatrix_uniformizedKernel_iff hG hπ hγ_pos.ne']
  exact and_iff_right hGen

/-- Canonical strictly dominating single-arm uniformization rate $g_{\max} + 1$. -/
@[expose]
noncomputable def ctCanonicalRate (G : S → Fin 2 → S → ℝ) : ℝ := maxExitRate G + 1

lemma ctCanonicalRate_def (G : S → Fin 2 → S → ℝ) : ctCanonicalRate G = maxExitRate G + 1 := rfl

/-- `ctCanonicalRate G` is strictly positive. -/
theorem ctCanonicalRate_pos (G : S → Fin 2 → S → ℝ) : 0 < ctCanonicalRate G := by
  linarith [ctCanonicalRate_def G, maxExitRate_nonneg G]

/-- `ctCanonicalRate G` is nonzero. -/
theorem ctCanonicalRate_ne_zero (G : S → Fin 2 → S → ℝ) : ctCanonicalRate G ≠ 0 :=
  (ctCanonicalRate_pos G).ne'

/-- `maxExitRate G` is strictly less than `ctCanonicalRate G`. -/
theorem maxExitRate_lt_ctCanonicalRate (G : S → Fin 2 → S → ℝ) :
    maxExitRate G < ctCanonicalRate G := by
  linarith [ctCanonicalRate_def G]

/-- `maxExitRate G` is at most `ctCanonicalRate G`. -/
theorem maxExitRate_le_ctCanonicalRate (G : S → Fin 2 → S → ℝ) :
    maxExitRate G ≤ ctCanonicalRate G :=
  (maxExitRate_lt_ctCanonicalRate G).le

/-- Rate invariance of `ctPolicyStationary`: for any nonzero uniformization rate `γ ≠ 0` at which
the uniformized policy chain is unichain, `ctPolicyStationary hUπ` coincides with
`policyStationary hU_γ`. -/
theorem ctPolicyStationary_eq_policyStationary_of_ne_zero {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_ne : γ ≠ 0) (hUπ : IsCTUnichainPolicy G π)
    (hU_γ : (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π).IsUnichain) :
    ctPolicyStationary hUπ = policyStationary hU_γ := by
  symm
  refine eq_ctPolicyStationary hUπ (isProbDist_policyStationary hU_γ) ?_
  exact (isStationaryMeasure_mdpPolicyTransitionMatrix_uniformizedKernel_iff hG hπ hγ_ne _).mp
    (isStationaryMeasure_policyStationary hU_γ)

/-- Rate invariance of `ctPolicyStationary` across every valid uniformization rate `γ > 0` with
`maxExitRate G ≤ γ`. -/
theorem ctPolicyStationary_eq_policyStationary {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ) (hUπ : IsCTUnichainPolicy G π) :
    ctPolicyStationary hUπ =
      policyStationary ((isCTUnichainPolicy_iff_isUnichain_uniformized hG hπ hγ_pos hγ).mp hUπ) :=
  ctPolicyStationary_eq_policyStationary_of_ne_zero hG hπ hγ_pos.ne' hUπ _

/-- At every nonzero uniformization rate `γ ≠ 0` where the uniformized policy chain is unichain,
`ctUniqueClosedClass hUπ` equals `hU_γ.uniqueClosedClass`. -/
theorem ctUniqueClosedClass_eq_uniqueClosedClass_of_ne_zero {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_ne : γ ≠ 0) (hUπ : IsCTUnichainPolicy G π)
    (hU_γ : (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π).IsUnichain) :
    ctUniqueClosedClass hUπ = hU_γ.uniqueClosedClass := by
  ext s
  rw [mem_ctUniqueClosedClass_iff,
    ctPolicyStationary_eq_policyStationary_of_ne_zero hG hπ hγ_ne hUπ hU_γ,
    policyStationary_pos_iff_mem_uniqueClosedClass]

/-- Across every valid uniformization rate `γ > 0` with `maxExitRate G ≤ γ`,
`ctUniqueClosedClass hUπ` agrees with the unique closed communicating class of the uniformized
policy chain. -/
theorem ctUniqueClosedClass_eq_uniqueClosedClass {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ) (hUπ : IsCTUnichainPolicy G π) :
    ctUniqueClosedClass hUπ =
      ((isCTUnichainPolicy_iff_isUnichain_uniformized hG hπ hγ_pos hγ).mp hUπ).uniqueClosedClass :=
  ctUniqueClosedClass_eq_uniqueClosedClass_of_ne_zero hG hπ hγ_pos.ne' hUπ _

/-- Rate invariance of `ctPolicyStateActionOccupancy` across every nonzero uniformization rate
`γ ≠ 0` where the uniformized policy chain is unichain. -/
theorem ctPolicyStateActionOccupancy_eq_policyStateActionOccupancy_of_ne_zero
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {γ : ℝ} (hγ_ne : γ ≠ 0) (hUπ : IsCTUnichainPolicy G π)
    (hU_γ : (mdpPolicyTransitionMatrix (uniformizedKernel G γ) π).IsUnichain) :
    ctPolicyStateActionOccupancy hUπ = policyStateActionOccupancy hU_γ := by
  ext ⟨s, a⟩
  rw [ctPolicyStateActionOccupancy_apply, policyStateActionOccupancy_apply,
    ctPolicyStationary_eq_policyStationary_of_ne_zero hG hπ hγ_ne hUπ hU_γ]

/-- Rate invariance of `ctSingleArmAverageReward`: for every valid uniformization rate `γ > 0` with
`maxExitRate G ≤ γ`, `ctSingleArmAverageReward` agrees with discrete-time `singleArmAverageReward`
at rate `γ`. -/
theorem ctSingleArmAverageReward_eq_singleArmAverageReward (r : S → Fin 2 → ℝ)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ)
    (hUπ : IsCTUnichainPolicy G π) :
    ctSingleArmAverageReward r hUπ =
      singleArmAverageReward r
        ((isCTUnichainPolicy_iff_isUnichain_uniformized hG hπ hγ_pos hγ).mp hUπ) := by
  rw [ctSingleArmAverageReward_def, singleArmAverageReward_def,
    ctPolicyStateActionOccupancy_eq_policyStateActionOccupancy_of_ne_zero hG hπ hγ_pos.ne' hUπ _]

/-- Rate invariance of `ctSingleArmActiveRate` across every valid uniformization rate `γ > 0` with
`maxExitRate G ≤ γ`. -/
theorem ctSingleArmActiveRate_eq_singleArmActiveRate {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ) (hUπ : IsCTUnichainPolicy G π) :
    ctSingleArmActiveRate hUπ =
      singleArmActiveRate
        ((isCTUnichainPolicy_iff_isUnichain_uniformized hG hπ hγ_pos hγ).mp hUπ) := by
  rw [ctSingleArmActiveRate_def, singleArmActiveRate_def,
    ctPolicyStateActionOccupancy_eq_policyStateActionOccupancy_of_ne_zero hG hπ hγ_pos.ne' hUπ _]

/-- Rate-independent continuous-time unichain MDP condition: `G` is a continuous-time MDP rate
kernel and every deterministic stationary policy `d : S → Fin 2` is unichain in continuous time. -/
@[expose]
def IsCTUnichainMDP (G : S → Fin 2 → S → ℝ) : Prop :=
  IsCTMDPRateKernel G ∧ ∀ d : S → Fin 2, IsCTUnichainPolicy G (deterministicPolicyMatrix d)

lemma isCTUnichainMDP_def (G : S → Fin 2 → S → ℝ) :
    IsCTUnichainMDP G =
      (IsCTMDPRateKernel G ∧
        ∀ d : S → Fin 2, IsCTUnichainPolicy G (deterministicPolicyMatrix d)) := rfl

@[simp, grind =]
lemma isCTUnichainMDP_iff (G : S → Fin 2 → S → ℝ) :
    IsCTUnichainMDP G ↔
      IsCTMDPRateKernel G ∧
        ∀ d : S → Fin 2, IsCTUnichainPolicy G (deterministicPolicyMatrix d) := Iff.rfl

lemma IsCTUnichainMDP.isCTMDPRateKernel {G : S → Fin 2 → S → ℝ} (hU : IsCTUnichainMDP G) :
    IsCTMDPRateKernel G := hU.1

lemma IsCTUnichainMDP.isCTUnichainPolicy_deterministic {G : S → Fin 2 → S → ℝ}
    (hU : IsCTUnichainMDP G) (d : S → Fin 2) :
    IsCTUnichainPolicy G (deterministicPolicyMatrix d) := hU.2 d

/-- Every continuous-time unichain MDP lives on a nonempty state space `S`. -/
theorem IsCTUnichainMDP.nonempty_state {G : S → Fin 2 → S → ℝ} (hU : IsCTUnichainMDP G) :
    Nonempty S := by
  by_contra hEmpty
  have : IsEmpty S := not_nonempty_iff.mp hEmpty
  exact absurd (hU.isCTUnichainPolicy_deterministic fun s ↦ isEmptyElim s).nonempty_state hEmpty

/-- Rate invariance of the unichain MDP condition: for any continuous-time MDP rate kernel `G` and
any uniformization rate `γ > 0` with `maxExitRate G ≤ γ`, `IsCTUnichainMDP G` holds if and only if
`IsUnichainMDP (uniformizedKernel G γ)` holds. -/
theorem isCTUnichainMDP_iff_isUnichainMDP_uniformizedKernel {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ) :
    IsCTUnichainMDP G ↔ IsUnichainMDP (uniformizedKernel G γ) := by
  rw [isCTUnichainMDP_iff, isUnichainMDP_iff, and_iff_right hG,
    and_iff_right (hG.isMDPTransitionKernel_uniformizedKernel hγ_pos hγ)]
  exact forall_congr' fun d ↦ isCTUnichainPolicy_iff_isUnichain_uniformized hG
    (isStochasticMatrix_deterministicPolicyMatrix d) hγ_pos hγ

/-- For any continuous-time unichain MDP `G` and valid uniformization rate `γ > 0` with
`maxExitRate G ≤ γ`, `uniformizedKernel G γ` is a discrete-time unichain MDP. -/
theorem IsCTUnichainMDP.isUnichainMDP_uniformizedKernel {G : S → Fin 2 → S → ℝ}
    (hU : IsCTUnichainMDP G) {γ : ℝ} (hγ_pos : 0 < γ) (hγ : maxExitRate G ≤ γ) :
    IsUnichainMDP (uniformizedKernel G γ) :=
  (isCTUnichainMDP_iff_isUnichainMDP_uniformizedKernel hU.1 hγ_pos hγ).mp hU

/-- Specialization of `IsCTUnichainMDP.isUnichainMDP_uniformizedKernel` at `ctCanonicalRate G`. -/
theorem IsCTUnichainMDP.isUnichainMDP_ctCanonicalRate {G : S → Fin 2 → S → ℝ}
    (hU : IsCTUnichainMDP G) : IsUnichainMDP (uniformizedKernel G (ctCanonicalRate G)) :=
  hU.isUnichainMDP_uniformizedKernel (ctCanonicalRate_pos G) (maxExitRate_le_ctCanonicalRate G)

/-- In a continuous-time unichain MDP `G`, every row-stochastic stationary policy `π` is unichain
in continuous time (`IsCTUnichainPolicy G π`). -/
theorem IsCTUnichainMDP.isCTUnichainPolicy {G : S → Fin 2 → S → ℝ} (hU : IsCTUnichainMDP G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) : IsCTUnichainPolicy G π :=
  (isCTUnichainPolicy_iff_isUnichain_uniformized hU.1 hπ (ctCanonicalRate_pos G)
    (maxExitRate_le_ctCanonicalRate G)).mpr
      (hU.isUnichainMDP_ctCanonicalRate.isUnichain_stochastic hπ)

/-- Equivalence between `IsCTUnichainMDP G` and continuous-time unichainness for every
row-stochastic stationary policy `π`. -/
theorem isCTUnichainMDP_iff_forall_isStochasticMatrix (G : S → Fin 2 → S → ℝ) :
    IsCTUnichainMDP G ↔ IsCTMDPRateKernel G ∧
      ∀ π : Matrix S (Fin 2) ℝ, IsStochasticMatrix π → IsCTUnichainPolicy G π :=
  ⟨fun hU ↦ ⟨hU.1, fun _ hπ ↦ hU.isCTUnichainPolicy hπ⟩,
    fun ⟨hG, hAll⟩ ↦ ⟨hG, fun d ↦ hAll _ (isStochasticMatrix_deterministicPolicyMatrix d)⟩⟩

/-- In a continuous-time unichain MDP `G`, the recurrent classes of any two row-stochastic policies
`π₁` and `π₂` have nonempty intersection. -/
theorem nonempty_inter_ctUniqueClosedClass_of_isCTUnichainMDP {G : S → Fin 2 → S → ℝ}
    (hU : IsCTUnichainMDP G) {π₁ π₂ : Matrix S (Fin 2) ℝ}
    (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂) :
    (ctUniqueClosedClass (hU.isCTUnichainPolicy hπ₁) ∩
      ctUniqueClosedClass (hU.isCTUnichainPolicy hπ₂)).Nonempty := by
  rw [ctUniqueClosedClass_eq_uniqueClosedClass hU.1 hπ₁ (ctCanonicalRate_pos G)
      (maxExitRate_le_ctCanonicalRate G),
    ctUniqueClosedClass_eq_uniqueClosedClass hU.1 hπ₂ (ctCanonicalRate_pos G)
      (maxExitRate_le_ctCanonicalRate G)]
  exact nonempty_inter_uniqueClosedClass_of_isUnichainMDP hU.isUnichainMDP_ctCanonicalRate hπ₁ hπ₂
end CTUnichainPolicyAndMDP

/-! ### Part 3: Single-Armed `LP-CT` Relaxation and $N$-Armed CTRB Upper Bound -/

section CTSingleArmLPDefs
variable {S : Type*} [Fintype S]

/-- Feasibility of a state-action occupancy vector `y : S × Fin 2 → ℝ` for the continuous-time
single-armed linear program with active budget fraction `α`. -/
@[expose]
def IsCTSingleArmLPFeasible (G : S → Fin 2 → S → ℝ) (α : ℝ) (y : S × Fin 2 → ℝ) : Prop :=
  (∑ s : S, y (s, 1) = α) ∧ (∀ s : S, ∑ s' : S, ∑ a : Fin 2, y (s', a) * G s' a s = 0) ∧
    (∑ sa : S × Fin 2, y sa = 1) ∧ (∀ sa : S × Fin 2, 0 ≤ y sa)

lemma isCTSingleArmLPFeasible_def (G : S → Fin 2 → S → ℝ) (α : ℝ) (y : S × Fin 2 → ℝ) :
    IsCTSingleArmLPFeasible G α y = ((∑ s : S, y (s, 1) = α) ∧
      (∀ s : S, ∑ s' : S, ∑ a : Fin 2, y (s', a) * G s' a s = 0) ∧
      (∑ sa : S × Fin 2, y sa = 1) ∧ (∀ sa : S × Fin 2, 0 ≤ y sa)) := rfl

@[simp, grind =]
lemma isCTSingleArmLPFeasible_iff (G : S → Fin 2 → S → ℝ) (α : ℝ) (y : S × Fin 2 → ℝ) :
    IsCTSingleArmLPFeasible G α y ↔ (∑ s : S, y (s, 1) = α) ∧
      (∀ s : S, ∑ s' : S, ∑ a : Fin 2, y (s', a) * G s' a s = 0) ∧
      (∑ sa : S × Fin 2, y sa = 1) ∧ (∀ sa : S × Fin 2, 0 ≤ y sa) := Iff.rfl

lemma IsCTSingleArmLPFeasible.budget {G : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsCTSingleArmLPFeasible G α y) : ∑ s : S, y (s, 1) = α := hy.1

lemma IsCTSingleArmLPFeasible.flow_balance {G : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsCTSingleArmLPFeasible G α y) (s : S) :
    ∑ s' : S, ∑ a : Fin 2, y (s', a) * G s' a s = 0 := hy.2.1 s

lemma IsCTSingleArmLPFeasible.sum_eq_one {G : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsCTSingleArmLPFeasible G α y) : ∑ sa : S × Fin 2, y sa = 1 := hy.2.2.1

lemma IsCTSingleArmLPFeasible.nonneg {G : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsCTSingleArmLPFeasible G α y) (sa : S × Fin 2) : 0 ≤ y sa := hy.2.2.2 sa

/-- Every feasible continuous-time single-arm LP occupancy vector is a probability distribution on
`S × Fin 2`. -/
theorem IsCTSingleArmLPFeasible.isProbDist {G : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsCTSingleArmLPFeasible G α y) : IsProbDist y :=
  isProbDist_iff.mpr ⟨hy.nonneg, hy.sum_eq_one⟩

/-- Any feasible continuous-time single-arm LP occupancy vector lives on a nonempty state space. -/
theorem IsCTSingleArmLPFeasible.nonempty_state {G : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsCTSingleArmLPFeasible G α y) : Nonempty S := by
  by_contra hEmpty
  have : IsEmpty S := not_nonempty_iff.mp hEmpty
  have h0 : ∑ sa : S × Fin 2, y sa = 0 := Finset.sum_of_isEmpty _
  linarith [hy.sum_eq_one]

/-- Optimality of a state-action occupancy vector `yOpt` for the continuous-time single-armed LP
relaxation with active budget fraction `α`. -/
@[expose]
def IsCTSingleArmLPOptimal (G : S → Fin 2 → S → ℝ) (r : S → Fin 2 → ℝ) (α : ℝ)
    (yOpt : S × Fin 2 → ℝ) : Prop :=
  IsCTSingleArmLPFeasible G α yOpt ∧
    ∀ y : S × Fin 2 → ℝ, IsCTSingleArmLPFeasible G α y → singleArmLPObj r y ≤ singleArmLPObj r yOpt

lemma isCTSingleArmLPOptimal_def (G : S → Fin 2 → S → ℝ) (r : S → Fin 2 → ℝ) (α : ℝ)
    (yOpt : S × Fin 2 → ℝ) : IsCTSingleArmLPOptimal G r α yOpt =
      (IsCTSingleArmLPFeasible G α yOpt ∧ ∀ y : S × Fin 2 → ℝ,
        IsCTSingleArmLPFeasible G α y → singleArmLPObj r y ≤ singleArmLPObj r yOpt) := rfl

@[simp, grind =]
lemma isCTSingleArmLPOptimal_iff (G : S → Fin 2 → S → ℝ) (r : S → Fin 2 → ℝ) (α : ℝ)
    (yOpt : S × Fin 2 → ℝ) : IsCTSingleArmLPOptimal G r α yOpt ↔
      IsCTSingleArmLPFeasible G α yOpt ∧ ∀ y : S × Fin 2 → ℝ,
        IsCTSingleArmLPFeasible G α y → singleArmLPObj r y ≤ singleArmLPObj r yOpt := Iff.rfl

lemma IsCTSingleArmLPOptimal.isCTSingleArmLPFeasible {G : S → Fin 2 → S → ℝ}
    {r : S → Fin 2 → ℝ} {α : ℝ} {yOpt : S × Fin 2 → ℝ}
    (h : IsCTSingleArmLPOptimal G r α yOpt) : IsCTSingleArmLPFeasible G α yOpt := h.1

lemma IsCTSingleArmLPOptimal.le_obj {G : S → Fin 2 → S → ℝ} {r : S → Fin 2 → ℝ}
    {α : ℝ} {yOpt y : S × Fin 2 → ℝ} (hOpt : IsCTSingleArmLPOptimal G r α yOpt)
    (hy : IsCTSingleArmLPFeasible G α y) : singleArmLPObj r y ≤ singleArmLPObj r yOpt :=
  hOpt.2 y hy

/-- For any feasible continuous-time single-arm LP occupancy vector `y`, the state marginal
`s ↦ y (s, 0) + y (s, 1)` satisfies generator balance under `inducedSingleArmPolicy y`. -/
theorem vecMul_ctPolicyGenerator_inducedSingleArmPolicy {G : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hy : IsCTSingleArmLPFeasible G α y) :
    (fun s ↦ y (s, 0) + y (s, 1)) ᵥ* ctPolicyGenerator G (inducedSingleArmPolicy y) = 0 := by
  ext s; rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ s' : S, (y (s', 0) + y (s', 1)) * ctPolicyGenerator G (inducedSingleArmPolicy y) s' s
      = ∑ s' : S, ∑ a : Fin 2,
          ((y (s', 0) + y (s', 1)) * inducedSingleArmPolicy y s' a) * G s' a s := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [ctPolicyGenerator_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ s' : S, ∑ a : Fin 2, y (s', a) * G s' a s :=
        Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          rw [sum_action_mul_inducedSingleArmPolicy hy.nonneg s' a]
    _ = 0 := hy.flow_balance s
end CTSingleArmLPDefs

section CTSingleArmLPUniformizedAndNArm
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Equivalence between continuous-time LP feasibility `IsCTSingleArmLPFeasible G α y` and
discrete-time LP feasibility `IsSingleArmLPFeasible (uniformizedKernel G γ) α y` at any nonzero
uniformization rate `γ ≠ 0`. -/
theorem isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {γ : ℝ} (hγ : γ ≠ 0)
    (α : ℝ) (y : S × Fin 2 → ℝ) :
    IsCTSingleArmLPFeasible G α y ↔ IsSingleArmLPFeasible (uniformizedKernel G γ) α y := by
  rw [isCTSingleArmLPFeasible_iff, isSingleArmLPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun s ↦ ?_
  have hsum : ∑ s' : S, ∑ a : Fin 2, y (s', a) * uniformizedKernel G γ s' a s =
      (∑ a : Fin 2, y (s, a)) + (1 / γ) * ∑ s' : S, ∑ a : Fin 2, y (s', a) * G s' a s := by
    simp_rw [hG.uniformizedKernel_eq_ite_add_div, mul_add, Finset.sum_add_distrib]
    congr 1
    · have hite (s' : S) : ∑ a : Fin 2, y (s', a) * (if s = s' then 1 else 0) =
          if s = s' then ∑ a : Fin 2, y (s', a) else 0 := by split_ifs <;> simp
      simp_rw [hite]; simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  exact ⟨fun h0 ↦ by rw [h0, mul_zero, add_zero], fun hflow ↦
    (mul_eq_zero.mp (by linarith :
      (1 / γ) * ∑ s', ∑ a, y (s', a) * G s' a s = 0)).resolve_left (one_div_ne_zero hγ)⟩

/-- Equivalence between `IsCTSingleArmLPOptimal G r α yOpt` and
`IsSingleArmLPOptimal (uniformizedKernel G γ) r α yOpt` at any nonzero uniformization rate `γ ≠ 0`.
-/
theorem isCTSingleArmLPOptimal_iff_isSingleArmLPOptimal_uniformizedKernel
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {γ : ℝ} (hγ : γ ≠ 0)
    (r : S → Fin 2 → ℝ) (α : ℝ) (yOpt : S × Fin 2 → ℝ) :
    IsCTSingleArmLPOptimal G r α yOpt ↔
      IsSingleArmLPOptimal (uniformizedKernel G γ) r α yOpt := by
  rw [isCTSingleArmLPOptimal_iff, isSingleArmLPOptimal_iff,
    isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hG hγ]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hG hγ]

/-- In a continuous-time unichain MDP `G`, the unique stationary state distribution of
`inducedSingleArmPolicy y` for any feasible `y` equals the state marginal
`s ↦ y (s, 0) + y (s, 1)`. -/
theorem ctPolicyStationary_inducedSingleArmPolicy {G : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hU : IsCTUnichainMDP G) (hy : IsCTSingleArmLPFeasible G α y) :
    ctPolicyStationary
        (hU.isCTUnichainPolicy (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) =
      fun s ↦ y (s, 0) + y (s, 1) := by
  symm
  refine eq_ctPolicyStationary _ ?_ (vecMul_ctPolicyGenerator_inducedSingleArmPolicy hy)
  rw [isProbDist_iff]
  refine ⟨fun s ↦ add_nonneg (hy.nonneg (s, 0)) (hy.nonneg (s, 1)), ?_⟩
  have hsum := hy.sum_eq_one
  rw [Fintype.sum_prod_type] at hsum
  simpa only [Fin.sum_univ_two] using hsum

/-- In a continuous-time unichain MDP `G`, the stationary state-action occupancy measure of
`inducedSingleArmPolicy y` for any feasible `y` equals `y`. -/
theorem ctPolicyStateActionOccupancy_inducedSingleArmPolicy {G : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hU : IsCTUnichainMDP G) (hy : IsCTSingleArmLPFeasible G α y) :
    ctPolicyStateActionOccupancy
        (hU.isCTUnichainPolicy (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) = y := by
  ext ⟨s, a⟩
  rw [ctPolicyStateActionOccupancy_apply, ctPolicyStationary_inducedSingleArmPolicy hU hy,
    sum_action_mul_inducedSingleArmPolicy hy.nonneg s a]

/-- In a continuous-time unichain MDP `G`, the average reward of `inducedSingleArmPolicy y` for any
feasible `y` equals `singleArmLPObj r y`. -/
theorem ctSingleArmAverageReward_inducedSingleArmPolicy {G : S → Fin 2 → S → ℝ}
    (r : S → Fin 2 → ℝ) {α : ℝ} {y : S × Fin 2 → ℝ} (hU : IsCTUnichainMDP G)
    (hy : IsCTSingleArmLPFeasible G α y) :
    ctSingleArmAverageReward r
        (hU.isCTUnichainPolicy (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) =
      singleArmLPObj r y := by
  rw [ctSingleArmAverageReward_def, ctPolicyStateActionOccupancy_inducedSingleArmPolicy hU hy,
    singleArmLPObj_def]

/-- In a continuous-time unichain MDP `G`, the active-action rate of `inducedSingleArmPolicy y` for
any feasible `y` equals the budget fraction `α`. -/
theorem ctSingleArmActiveRate_inducedSingleArmPolicy {G : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hU : IsCTUnichainMDP G) (hy : IsCTSingleArmLPFeasible G α y) :
    ctSingleArmActiveRate
        (hU.isCTUnichainPolicy (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) = α := by
  rw [ctSingleArmActiveRate_def, ctPolicyStateActionOccupancy_inducedSingleArmPolicy hU hy,
    hy.budget]

/-- Stationary joint state-action distribution of an $N$-armed continuous-time restless bandit
policy satisfying `IsProbDist μ`, the hard budget constraint $\sum_{i=1}^N A_i = B$, and per-arm
continuous-time generator flow balance. -/
@[expose]
def IsCTNArmStationaryJointDist (N : ℕ) (G : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : Prop :=
  IsProbDist μ ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
    (∀ i : Fin N, ∀ s : S, ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * G s' a s = 0)

lemma isCTNArmStationaryJointDist_def (N : ℕ) (G : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    IsCTNArmStationaryJointDist N G B μ =
      (IsProbDist μ ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ i : Fin N, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * G s' a s = 0)) := rfl

@[simp, grind =]
lemma isCTNArmStationaryJointDist_iff (N : ℕ) (G : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    IsCTNArmStationaryJointDist N G B μ ↔
      IsProbDist μ ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ i : Fin N, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * G s' a s = 0) := Iff.rfl

lemma IsCTNArmStationaryJointDist.isProbDist {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmStationaryJointDist N G B μ) :
    IsProbDist μ := hμ.1

lemma IsCTNArmStationaryJointDist.budget {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmStationaryJointDist N G B μ)
    {x : (Fin N → S) × (Fin N → Fin 2)} (hx : 0 < μ x) : ∑ i : Fin N, (x.2 i).val = B :=
  hμ.2.1 x hx

lemma IsCTNArmStationaryJointDist.flow_balance {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmStationaryJointDist N G B μ)
    (i : Fin N) (s : S) : ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * G s' a s = 0 :=
  hμ.2.2 i s

/-- Equivalence between `IsCTNArmStationaryJointDist N G B μ` and discrete-time
`IsNArmStationaryJointDist N (uniformizedKernel G γ) B μ` for any nonzero rate `γ ≠ 0`. -/
theorem isCTNArmStationaryJointDist_iff_isNArmStationaryJointDist_uniformizedKernel
    {N B : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {γ : ℝ} (hγ : γ ≠ 0)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    IsCTNArmStationaryJointDist N G B μ ↔
      IsNArmStationaryJointDist N (uniformizedKernel G γ) B μ := by
  rw [isCTNArmStationaryJointDist_iff, isProbDist_iff, isNArmStationaryJointDist_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall_congr' fun s ↦ ?_
  have hsum : ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * uniformizedKernel G γ s' a s =
      (∑ a : Fin 2, armMarginal μ i (s, a)) +
        (1 / γ) * ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * G s' a s := by
    simp_rw [hG.uniformizedKernel_eq_ite_add_div, mul_add, Finset.sum_add_distrib]
    congr 1
    · have hite (s' : S) : ∑ a : Fin 2, armMarginal μ i (s', a) * (if s = s' then 1 else 0) =
          if s = s' then ∑ a : Fin 2, armMarginal μ i (s', a) else 0 := by split_ifs <;> simp
      simp_rw [hite]; simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  exact ⟨fun h0 ↦ by rw [h0, mul_zero, add_zero], fun hflow ↦
    (mul_eq_zero.mp (by linarith :
      (1 / γ) * ∑ s', ∑ a, armMarginal μ i (s', a) * G s' a s = 0)).resolve_left
      (one_div_ne_zero hγ)⟩

/-- Specialization of `isCTNArmStationaryJointDist_iff_isNArmStationaryJointDist_uniformizedKernel`
at `ctCanonicalRate G`. -/
theorem IsCTNArmStationaryJointDist.isNArmStationaryJointDist_ctCanonicalRate
    {N B : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmStationaryJointDist N G B μ) :
    IsNArmStationaryJointDist N (uniformizedKernel G (ctCanonicalRate G)) B μ :=
  (isCTNArmStationaryJointDist_iff_isNArmStationaryJointDist_uniformizedKernel hG
    (ctCanonicalRate_ne_zero G) μ).mp hμ

/-- The empirical arm-averaged state-action occupancy `empiricalArmOccupancy μ` of any valid
$N$-armed continuous-time stationary joint distribution `μ` with budget $B = \alpha N$ is feasible
for the continuous-time single-armed LP relaxation. -/
theorem isCTSingleArmLPFeasible_empiricalArmOccupancy {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {α : ℝ} {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hN : 0 < N)
    (hB : (B : ℝ) = α * (N : ℝ)) (hμ : IsCTNArmStationaryJointDist N G B μ) :
    IsCTSingleArmLPFeasible G α (empiricalArmOccupancy μ) := by
  rw [isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hG
    (ctCanonicalRate_ne_zero G)]
  exact isSingleArmLPFeasible_empiricalArmOccupancy hN hB
    (hμ.isNArmStationaryJointDist_ctCanonicalRate hG)

/-- Continuous-time single-armed LP relaxation upper bound ($V_1^{\mathrm{rel}} \ge V_N^*$): for
any valid $N$-armed continuous-time stationary joint distribution `μ` with budget $B = \alpha N$
and any optimal single-armed LP solution `yOpt`, `nArmAverageReward N r μ ≤ singleArmLPObj r yOpt`.
-/
theorem nArmAverageReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal {N B : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {r : S → Fin 2 → ℝ} {α : ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} {yOpt : S × Fin 2 → ℝ} (hN : 0 < N)
    (hB : (B : ℝ) = α * (N : ℝ)) (hμ : IsCTNArmStationaryJointDist N G B μ)
    (hyOpt : IsCTSingleArmLPOptimal G r α yOpt) :
    nArmAverageReward N r μ ≤ singleArmLPObj r yOpt := by
  rw [← singleArmLPObj_empiricalArmOccupancy r μ]
  exact hyOpt.le_obj (isCTSingleArmLPFeasible_empiricalArmOccupancy hG hN hB hμ)
end CTSingleArmLPUniformizedAndNArm

/-! ### Part 4: Eq. `(14)` Continuous-Time Cesàro Relaxation Upper Bound -/

section CTNArmCesaroRelaxation
variable {S : Type*} [Fintype S]

private lemma tendsto_finset_sum_ct {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuous-time finite-horizon time-averaged distribution
$\frac{1}{T} \int_0^T \mu(t)\,dt$ of a time-indexed family `μ : ℝ → Ω → ℝ`. -/
@[expose]
noncomputable def ctTimeAvgDist {Ω : Type*} (μ : ℝ → Ω → ℝ) (T : ℝ) (x : Ω) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, μ t x

lemma ctTimeAvgDist_def {Ω : Type*} (μ : ℝ → Ω → ℝ) (T : ℝ) :
    ctTimeAvgDist μ T = fun x ↦ (1 / T) * ∫ t in (0 : ℝ)..T, μ t x := rfl

@[simp, grind =]
lemma ctTimeAvgDist_apply {Ω : Type*} (μ : ℝ → Ω → ℝ) (T : ℝ) (x : Ω) :
    ctTimeAvgDist μ T x = (1 / T) * ∫ t in (0 : ℝ)..T, μ t x := rfl

/-- Continuous-time finite-horizon $N$-armed Cesàro time-average reward
$\frac{1}{T} \int_0^T \frac{1}{N} \sum_{i=1}^N \mathbb{E}[r(S_i(t), A_i(t))]\,dt$
matching Eq. (14). -/
@[expose]
noncomputable def nArmCTFiniteHorizonAvgReward {N : ℕ} (r : S → Fin 2 → ℝ)
    (μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, nArmAverageReward N r (μ t)

lemma nArmCTFiniteHorizonAvgReward_def {N : ℕ} (r : S → Fin 2 → ℝ)
    (μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ) (T : ℝ) :
    nArmCTFiniteHorizonAvgReward r μ T =
      (1 / T) * ∫ t in (0 : ℝ)..T, nArmAverageReward N r (μ t) := rfl

/-- The continuous-time finite-horizon $N$-armed average reward equals `nArmAverageReward`
evaluated at `ctTimeAvgDist μ T` whenever each coordinate `t ↦ μ t x` is interval integrable on
`0..T`. -/
theorem nArmCTFiniteHorizonAvgReward_eq_nArmAverageReward_ctTimeAvgDist {N : ℕ}
    (r : S → Fin 2 → ℝ) {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ} {T : ℝ}
    (hint : ∀ x : (Fin N → S) × (Fin N → Fin 2), IntervalIntegrable (fun t ↦ μ t x) volume 0 T) :
    nArmCTFiniteHorizonAvgReward r μ T = nArmAverageReward N r (ctTimeAvgDist μ T) := by
  rw [nArmCTFiniteHorizonAvgReward_def, nArmAverageReward_def]
  simp_rw [nArmAverageReward_def, ctTimeAvgDist_apply]
  have hint_prod : ∀ x ∈ (Finset.univ : Finset ((Fin N → S) × (Fin N → Fin 2))),
      IntervalIntegrable (fun t ↦ μ t x * ∑ i : Fin N, r (x.1 i) (x.2 i)) volume 0 T :=
    fun x _ ↦ (hint x).mul_const _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hint_prod]
  simp_rw [intervalIntegral.integral_mul_const]
  rw [mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [mul_assoc]

section CTTrajectory
variable [DecidableEq S]

private lemma fin_two_val_cast_eq_ite_ct (a : Fin 2) :
    ((a.val : ℕ) : ℝ) = if a = 1 then 1 else 0 := by fin_cases a <;> simp

/-- Valid continuous-time $N$-armed policy trajectory law
`μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ` satisfying for all `t ≥ 0`: probability normalization,
continuity on `[0, ∞)`, the hard budget constraint Eq. (15)
($\sum_{i=1}^N A_i(t) = B$), and the Kolmogorov forward integral identity under rate kernel `G`. -/
@[expose]
def IsCTNArmTrajectoryDist (N : ℕ) (G : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → IsProbDist (μ t)) ∧
    (∀ x : (Fin N → S) × (Fin N → Fin 2), ContinuousOn (fun t ↦ μ t x) (Set.Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : (Fin N → S) × (Fin N → Fin 2),
      0 < μ t x → ∑ i : Fin N, (x.2 i).val = B) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ i : Fin N, ∀ s : S,
      (∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ T x) -
          (∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ 0 x) =
        ∫ t in (0 : ℝ)..T, ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * G s' a s)

lemma isCTNArmTrajectoryDist_def (N : ℕ) (G : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ) : IsCTNArmTrajectoryDist N G B μ =
      ((∀ t : ℝ, 0 ≤ t → IsProbDist (μ t)) ∧
        (∀ x : (Fin N → S) × (Fin N → Fin 2), ContinuousOn (fun t ↦ μ t x) (Set.Ici 0)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x : (Fin N → S) × (Fin N → Fin 2),
          0 < μ t x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ i : Fin N, ∀ s : S,
          (∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ T x) -
              (∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ 0 x) =
            ∫ t in (0 : ℝ)..T,
              ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * G s' a s)) := rfl

/-- Every stationary continuous-time joint distribution `IsCTNArmStationaryJointDist N G B μ`
defines a constant `IsCTNArmTrajectoryDist`. -/
theorem isCTNArmTrajectoryDist_const {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmStationaryJointDist N G B μ) :
    IsCTNArmTrajectoryDist N G B (fun _ ↦ μ) := by
  refine ⟨fun _ _ ↦ hμ.isProbDist, fun _ ↦ continuousOn_const, fun _ _ _ hx ↦ hμ.budget hx,
    fun T _ i s ↦ ?_⟩
  simp_rw [hμ.flow_balance i s, intervalIntegral.integral_zero, sub_self]

private lemma intervalIntegrable_of_isCTNArmTrajectoryDist {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmTrajectoryDist N G B μ)
    {T : ℝ} (hT : 0 ≤ T) (x : (Fin N → S) × (Fin N → Fin 2)) :
    IntervalIntegrable (fun t ↦ μ t x) volume 0 T := by
  refine ((hμ.2.1 x).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le hT]
  exact fun _ ht ↦ ht.1

private lemma intervalIntegrable_armMarginal_of_isCTNArmTrajectoryDist {N B : ℕ}
    {G : S → Fin 2 → S → ℝ} {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμ : IsCTNArmTrajectoryDist N G B μ) {T : ℝ} (hT : 0 ≤ T) (i : Fin N) (sa : S × Fin 2) :
    IntervalIntegrable (fun t ↦ armMarginal (μ t) i sa) volume 0 T := by
  simp_rw [armMarginal_apply, Finset.sum_filter]
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun x _ ↦ by
    by_cases hx : x.1 i = sa.1 ∧ x.2 i = sa.2
    · simp [hx, intervalIntegrable_of_isCTNArmTrajectoryDist hμ hT x]
    · simp [hx]

private lemma isProbDist_ctTimeAvgDist {Ω : Type*} [Fintype Ω] {μ : ℝ → Ω → ℝ}
    (hProb : ∀ t ≥ 0, IsProbDist (μ t))
    (hInt : ∀ T ≥ 0, ∀ x, IntervalIntegrable (fun t ↦ μ t x) volume 0 T)
    {T : ℝ} (hT : 0 < T) : IsProbDist (ctTimeAvgDist μ T) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [ctTimeAvgDist_apply]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_)
    exact (hProb t ht.1).nonneg x
  · simp_rw [ctTimeAvgDist_apply, ← Finset.mul_sum]
    rw [← intervalIntegral.integral_finsetSum fun x _ ↦ hInt T hT.le x]
    have hcongr : ∫ t in (0 : ℝ)..T, ∑ x : Ω, μ t x = ∫ _t in (0 : ℝ)..T, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      exact (hProb t ht.1).sum_eq_one
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      one_div_mul_cancel hT.ne']

private lemma empiricalArmOccupancy_ctTimeAvgDist_mem_Icc {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμ : IsCTNArmTrajectoryDist N G B μ) {T : ℝ} (hT : 0 < T) (sa : S × Fin 2) :
    empiricalArmOccupancy (ctTimeAvgDist μ T) sa ∈ Set.Icc (0 : ℝ) 1 := by
  have hprob := isProbDist_ctTimeAvgDist hμ.1
    (fun T' hT' x ↦ intervalIntegrable_of_isCTNArmTrajectoryDist hμ hT' x) hT
  refine ⟨?_, ?_⟩
  · rw [empiricalArmOccupancy_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [armMarginal_apply]
    exact Finset.sum_nonneg fun x _ ↦ hprob.nonneg x
  · rw [empiricalArmOccupancy_apply]
    have hle : ∀ i : Fin N, armMarginal (ctTimeAvgDist μ T) i sa ≤ 1 := fun i ↦ by
      rw [← hprob.sum_eq_one, armMarginal_apply, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hprob.nonneg x
    calc (1 / (N : ℝ)) * ∑ i : Fin N, armMarginal (ctTimeAvgDist μ T) i sa
        ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
      _ = 1 := by simp [Nat.cast_ne_zero.mpr hN.ne']

private lemma empiricalArmOccupancy_ctTimeAvgDist_budget {N B : ℕ} (hN : 0 < N) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {G : S → Fin 2 → S → ℝ}
    {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmTrajectoryDist N G B μ)
    {T : ℝ} (hT : 0 < T) :
    ∑ s : S, empiricalArmOccupancy (ctTimeAvgDist μ T) (s, 1) = α := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hprobAvg := isProbDist_ctTimeAvgDist hμ.1
    (fun T' hT' x ↦ intervalIntegrable_of_isCTNArmTrajectoryDist hμ hT' x) hT
  have hbudAvg : ∀ x : (Fin N → S) × (Fin N → Fin 2),
      0 < ctTimeAvgDist μ T x → ∑ i : Fin N, (x.2 i).val = B := by
    intro x hx
    rw [ctTimeAvgDist_apply] at hx
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, μ t x := by
      by_contra hle; push Not at hle
      have hmul : (1 / T) * ∫ t in (0 : ℝ)..T, μ t x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith
    have hex : ∃ t ∈ Set.Icc (0 : ℝ) T, 0 < μ t x := by
      by_contra hnone; push Not at hnone
      have hzero : ∫ t in (0 : ℝ)..T, μ t x = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, μ t x = ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hT.le] at ht
          exact le_antisymm (hnone t ht) ((hμ.1 t ht.1).nonneg x)
        rw [hcongr, intervalIntegral.integral_zero]
      linarith
    obtain ⟨t, ht, ht_pos⟩ := hex
    exact hμ.2.2.1 t ht.1 x ht_pos
  simp_rw [empiricalArmOccupancy_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_state_armMarginal, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hact_sum : ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ i : Fin N,
      (if x.2 i = 1 then ctTimeAvgDist μ T x else 0) = (B : ℝ) := by
    calc ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ i : Fin N,
            (if x.2 i = 1 then ctTimeAvgDist μ T x else 0)
        = ∑ x : (Fin N → S) × (Fin N → Fin 2),
            ctTimeAvgDist μ T x * ∑ i : Fin N, ((x.2 i).val : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fin_two_val_cast_eq_ite_ct (x.2 i)]; split_ifs <;> ring
      _ = ∑ x : (Fin N → S) × (Fin N → Fin 2), ctTimeAvgDist μ T x * (B : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases eq_or_lt_of_le (hprobAvg.nonneg x) with hx0 | hx_pos
          · rw [← hx0, zero_mul, zero_mul]
          · rw [← Nat.cast_sum, hbudAvg x hx_pos]
      _ = (B : ℝ) := by rw [← Finset.sum_mul, hprobAvg.sum_eq_one, one_mul]
  rw [hact_sum, hB]; field_simp [hN_ne]

private lemma armMarginal_ctTimeAvgDist {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmTrajectoryDist N G B μ)
    {T : ℝ} (hT : 0 ≤ T) (i : Fin N) (sa : S × Fin 2) :
    armMarginal (ctTimeAvgDist μ T) i sa = (1 / T) * ∫ t in (0 : ℝ)..T, armMarginal (μ t) i sa := by
  simp_rw [armMarginal_apply, ctTimeAvgDist_apply, ← Finset.mul_sum, Finset.sum_filter]
  congr 1
  symm
  have hif : ∀ x : (Fin N → S) × (Fin N → Fin 2),
      (if x.1 i = sa.1 ∧ x.2 i = sa.2 then ∫ t in (0 : ℝ)..T, μ t x else 0) =
        ∫ t in (0 : ℝ)..T, (if x.1 i = sa.1 ∧ x.2 i = sa.2 then μ t x else 0) :=
    fun x ↦ by split_ifs <;> simp
  simp_rw [hif]
  refine intervalIntegral.integral_finsetSum fun x _ ↦ ?_
  by_cases hx : x.1 i = sa.1 ∧ x.2 i = sa.2
  · simp [hx, intervalIntegrable_of_isCTNArmTrajectoryDist hμ hT x]
  · simp [hx]

/-- Continuous-time Kolmogorov flow-balance error bound for `empiricalArmOccupancy
(ctTimeAvgDist μ T)` along any `IsCTNArmTrajectoryDist`: bounded by `1 / T`. -/
theorem abs_empiricalArmOccupancy_ctTimeAvgDist_flow_error_le {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμ : IsCTNArmTrajectoryDist N G B μ) {T : ℝ} (hT : 0 < T) (s : S) :
    |∑ s' : S, ∑ a : Fin 2, empiricalArmOccupancy (ctTimeAvgDist μ T) (s', a) * G s' a s| ≤
      1 / T := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let stateMarg (t : ℝ) (i : Fin N) : ℝ :=
    ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ t x
  have hstep : ∀ i : Fin N,
      ∑ s' : S, ∑ a : Fin 2, armMarginal (ctTimeAvgDist μ T) i (s', a) * G s' a s =
        (1 / T) * (stateMarg T i - stateMarg 0 i) := fun i ↦ by
    simp_rw [armMarginal_ctTimeAvgDist hμ hT.le]
    have hswap :
        ∑ s' : S, ∑ a : Fin 2, ((1 / T) * ∫ t in (0 : ℝ)..T, armMarginal (μ t) i (s', a)) *
            G s' a s =
          (1 / T) * ∫ t in (0 : ℝ)..T,
            ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * G s' a s := by
      calc ∑ s' : S, ∑ a : Fin 2,
              ((1 / T) * ∫ t in (0 : ℝ)..T, armMarginal (μ t) i (s', a)) * G s' a s
          = (1 / T) * ∑ s' : S, ∑ a : Fin 2,
              ∫ t in (0 : ℝ)..T, armMarginal (μ t) i (s', a) * G s' a s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [mul_assoc, intervalIntegral.integral_mul_const]
        _ = (1 / T) * ∫ t in (0 : ℝ)..T,
              ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * G s' a s := by
            congr 1; symm
            have hint1 : ∀ s' ∈ (Finset.univ : Finset S), IntervalIntegrable
                (fun t ↦ ∑ a : Fin 2, armMarginal (μ t) i (s', a) * G s' a s) volume 0 T :=
              fun s' _ ↦ by
                simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun a _ ↦
                  (intervalIntegrable_armMarginal_of_isCTNArmTrajectoryDist
                    hμ hT.le i (s', a)).mul_const _
            rw [intervalIntegral.integral_finsetSum hint1]
            refine Finset.sum_congr rfl fun s' _ ↦
              intervalIntegral.integral_finsetSum fun a _ ↦
                (intervalIntegrable_armMarginal_of_isCTNArmTrajectoryDist
                  hμ hT.le i (s', a)).mul_const _
    rw [hswap, ← hμ.2.2.2 T hT.le i s]
  have havg :
      ∑ s' : S, ∑ a : Fin 2, empiricalArmOccupancy (ctTimeAvgDist μ T) (s', a) * G s' a s =
        (1 / (N : ℝ)) * ∑ i : Fin N, (1 / T) * (stateMarg T i - stateMarg 0 i) := by
    simp_rw [empiricalArmOccupancy_apply]
    calc ∑ s' : S, ∑ a : Fin 2,
            ((1 / (N : ℝ)) * ∑ i : Fin N, armMarginal (ctTimeAvgDist μ T) i (s', a)) * G s' a s
        = ∑ s' : S, ∑ a : Fin 2, ∑ i : Fin N,
            (1 / (N : ℝ)) * (armMarginal (ctTimeAvgDist μ T) i (s', a) * G s' a s) := by
          refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ s' : S, ∑ i : Fin N, ∑ a : Fin 2,
            (1 / (N : ℝ)) * (armMarginal (ctTimeAvgDist μ T) i (s', a) * G s' a s) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ s' : S, ∑ a : Fin 2,
            (1 / (N : ℝ)) * (armMarginal (ctTimeAvgDist μ T) i (s', a) * G s' a s) :=
          Finset.sum_comm
      _ = (1 / (N : ℝ)) * ∑ i : Fin N,
            ∑ s' : S, ∑ a : Fin 2, armMarginal (ctTimeAvgDist μ T) i (s', a) * G s' a s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum ..).symm
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, (1 / T) * (stateMarg T i - stateMarg 0 i) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hstep i
  have hbound : ∀ i : Fin N, |stateMarg T i - stateMarg 0 i| ≤ 1 := fun i ↦ by
    have h01 : ∀ t : ℝ, 0 ≤ t → 0 ≤ stateMarg t i ∧ stateMarg t i ≤ 1 := fun t ht ↦ by
      refine ⟨Finset.sum_nonneg fun x _ ↦ (hμ.1 t ht).nonneg x, ?_⟩
      dsimp only [stateMarg]
      rw [← (hμ.1 t ht).sum_eq_one, Finset.sum_filter]
      exact Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp [(hμ.1 t ht).nonneg x]
    rw [abs_sub_le_iff]
    constructor <;> linarith [(h01 T hT.le).1, (h01 T hT.le).2, (h01 0 le_rfl).1, (h01 0 le_rfl).2]
  rw [havg, abs_mul, abs_of_pos (by positivity)]
  calc (1 / (N : ℝ)) * |∑ i : Fin N, (1 / T) * (stateMarg T i - stateMarg 0 i)|
      ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |(1 / T) * (stateMarg T i - stateMarg 0 i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (1 / T) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [abs_mul, abs_of_pos (by positivity)]
        simpa using mul_le_mul_of_nonneg_left (hbound i) (by positivity : (0 : ℝ) ≤ 1 / T)
    _ = 1 / T := by simp [hN_ne]

/-- **Eq. `(14)` Continuous-time Cesàro relaxation upper bound (Eq. (14),
Eq. (LP-CT)):** for any valid continuous-time $N$-armed trajectory law
`μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ` with hard budget $B = \alpha N$ and any optimal
`LP-CT` occupancy `yOpt`, `nArmCTFiniteHorizonAvgReward r μ T ≤ singleArmLPObj r yOpt + ε`
eventually as `T → ∞`. -/
theorem eventually_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_add {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (r : S → Fin 2 → ℝ) {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ))
    {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsCTNArmTrajectoryDist N G B μ)
    {yOpt : S × Fin 2 → ℝ} (hyOpt : IsCTSingleArmLPOptimal G r α yOpt)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, nArmCTFiniteHorizonAvgReward r μ T ≤ singleArmLPObj r yOpt + ε := by
  by_contra hnot
  have hfreq : ∃ᶠ T : ℝ in atTop, singleArmLPObj r yOpt + ε < nArmCTFiniteHorizonAvgReward r μ T :=
    (Filter.not_eventually.mp hnot).mono fun _ h ↦ not_le.mp h
  have hseq_ex : ∀ k : ℕ, ∃ T : ℝ, (k + 1 : ℝ) ≤ T ∧
      singleArmLPObj r yOpt + ε < nArmCTFiniteHorizonAvgReward r μ T := fun k ↦
    Filter.frequently_atTop.mp hfreq (k + 1 : ℝ)
  choose Tseq hT_ge hT_prop using hseq_ex
  let seq : ℕ → S × Fin 2 → ℝ := fun k ↦ empiricalArmOccupancy (ctTimeAvgDist μ (Tseq k))
  have hT_pos : ∀ k : ℕ, 0 < Tseq k := fun k ↦ lt_of_lt_of_le (by positivity) (hT_ge k)
  have hK : IsCompact (Set.pi Set.univ fun _ : S × Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ k : ℕ, seq k ∈ Set.pi Set.univ fun _ : S × Fin 2 ↦ Set.Icc (0 : ℝ) 1 :=
    fun k sa _ ↦ empiricalArmOccupancy_ctTimeAvgDist_mem_Icc hN hμ (hT_pos k) sa
  obtain ⟨yInf, _, ψ, hψ_mono, hyInf_lim⟩ := hK.tendsto_subseq hmem
  have hT_tendsto : Tendsto (fun k : ℕ ↦ (1 : ℝ) / Tseq (ψ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ψ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by
          have hkψ : k ≤ ψ k := hψ_mono.id_le k
          omega⟩)
    refine squeeze_zero_norm (fun k ↦ ?_) h1
    have hpos := hT_pos (ψ k)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle : ((ψ k + 1 : ℕ) : ℝ) ≤ Tseq (ψ k) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith [hT_ge (ψ k)]
    exact one_div_le_one_div_of_le (by positivity) hle
  have hyInf_feas : IsCTSingleArmLPFeasible G α yInf := by
    rw [isCTSingleArmLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hconst : ∀ k : ℕ, ∑ s : S, seq (ψ k) (s, 1) = α := fun k ↦
        empiricalArmOccupancy_ctTimeAvgDist_budget hN hB hμ (hT_pos (ψ k))
      have hlim : Tendsto (fun k ↦ ∑ s : S, seq (ψ k) (s, 1)) atTop
          (𝓝 (∑ s : S, yInf (s, 1))) :=
        tendsto_finset_sum_ct _ fun s _ ↦
          (continuous_apply (s, 1)).continuousAt.tendsto.comp hyInf_lim
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
    · intro s
      have herr : Tendsto (fun k ↦
          ∑ s' : S, ∑ a : Fin 2, seq (ψ k) (s', a) * G s' a s) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_) hT_tendsto
        rw [Real.norm_eq_abs]
        exact abs_empiricalArmOccupancy_ctTimeAvgDist_flow_error_le hN hμ (hT_pos (ψ k)) s
      have hlim : Tendsto (fun k ↦
          ∑ s' : S, ∑ a : Fin 2, seq (ψ k) (s', a) * G s' a s) atTop
          (𝓝 (∑ s' : S, ∑ a : Fin 2, yInf (s', a) * G s' a s)) := by
        refine tendsto_finset_sum_ct _ fun s' _ ↦ tendsto_finset_sum_ct _ fun a _ ↦ ?_
        exact ((continuous_apply (s', a)).continuousAt.tendsto.comp hyInf_lim).mul_const _
      exact tendsto_nhds_unique hlim herr
    · have hconst : ∀ k : ℕ, ∑ sa : S × Fin 2, seq (ψ k) sa = 1 := fun k ↦ by
        have hprob := isProbDist_ctTimeAvgDist hμ.1
          (fun T' hT' x ↦ intervalIntegrable_of_isCTNArmTrajectoryDist hμ hT' x) (hT_pos (ψ k))
        simp_rw [seq, empiricalArmOccupancy_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [sum_armMarginal, hprob.sum_eq_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')
      have hlim : Tendsto (fun k ↦ ∑ sa : S × Fin 2, seq (ψ k) sa) atTop
          (𝓝 (∑ sa : S × Fin 2, yInf sa)) :=
        tendsto_finset_sum_ct _ fun sa _ ↦ (continuous_apply sa).continuousAt.tendsto.comp hyInf_lim
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
    · intro sa
      have hlim : Tendsto (fun k ↦ seq (ψ k) sa) atTop (𝓝 (yInf sa)) :=
        (continuous_apply sa).continuousAt.tendsto.comp hyInf_lim
      exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ (hmem (ψ k) sa (Set.mem_univ _)).1)
  have hobj_lim : Tendsto (fun k ↦ singleArmLPObj r (seq (ψ k))) atTop
      (𝓝 (singleArmLPObj r yInf)) := by
    refine tendsto_finset_sum_ct _ fun s _ ↦ tendsto_finset_sum_ct _ fun a _ ↦ ?_
    exact tendsto_const_nhds.mul ((continuous_apply (s, a)).continuousAt.tendsto.comp hyInf_lim)
  have hge : singleArmLPObj r yOpt + ε ≤ singleArmLPObj r yInf := by
    refine ge_of_tendsto hobj_lim (Eventually.of_forall fun k ↦ ?_)
    have hval := hT_prop (ψ k)
    have hint : ∀ x, IntervalIntegrable (fun t ↦ μ t x) volume 0 (Tseq (ψ k)) :=
      fun x ↦ intervalIntegrable_of_isCTNArmTrajectoryDist hμ (hT_pos (ψ k)).le x
    rw [nArmCTFiniteHorizonAvgReward_eq_nArmAverageReward_ctTimeAvgDist r hint,
      ← singleArmLPObj_empiricalArmOccupancy] at hval
    exact hval.le
  linarith [hyOpt.le_obj hyInf_feas]

/-- **Eq. `(14)` Continuous-time Cesàro limit upper bound ($V_N^\pi \le V_1^{\mathrm{rel}}$):**
if the finite-horizon continuous-time Cesàro average reward of any valid $N$-armed trajectory law
`μ` with hard budget $B = \alpha N$ converges to `V`, then `V ≤ singleArmLPObj r yOpt`. -/
theorem tendsto_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal
    {N B : ℕ} (hN : 0 < N) {G : S → Fin 2 → S → ℝ} (r : S → Fin 2 → ℝ) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {μ : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμ : IsCTNArmTrajectoryDist N G B μ) {yOpt : S × Fin 2 → ℝ}
    (hyOpt : IsCTSingleArmLPOptimal G r α yOpt) {V : ℝ}
    (hV : Tendsto (nArmCTFiniteHorizonAvgReward r μ) atTop (𝓝 V)) :
    V ≤ singleArmLPObj r yOpt := by
  by_contra hlt
  push Not at hlt
  let ε := (V - singleArmLPObj r yOpt) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hev := eventually_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_add hN r hB hμ hyOpt hε
  have hle : V ≤ singleArmLPObj r yOpt + ε := le_of_tendsto hV hev
  dsimp only [ε] at hle
  linarith

end CTTrajectory

end CTNArmCesaroRelaxation

end Papers.arxiv_2306_00196
