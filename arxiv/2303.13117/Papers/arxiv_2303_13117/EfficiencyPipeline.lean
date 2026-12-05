module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching Pui Wan, Tung Li, and Jason Min Wang,
   "RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research",
   arXiv:2303.13117 (v1), https://arxiv.org/abs/2303.13117v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2303_13117.AttentionArch
public import Papers.arxiv_2303_13117.PolicyGradient
public import Papers.arxiv_2303_13117.RoutingEnv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Minibatch PPO–Adam Training, Efficiency Calculus, and End-to-End RLOR Pipeline

Integrates the RLOR routing environments (`RoutingEnv`), refactored Attention–Actor–Critic
architecture (`AttentionArch`), policy-gradient and PPO surrogate calculus (`PolicyGradient`),
first-order Adam optimizer (`Adam`), and optimality-gap calculus (`VariableNeighborhoodSearch`)
across Sections 1, 3, 4, 5, 7, 8, and Appendix B.2 of `arXiv:2303.13117v1`:

1. **Minibatch Partitioning, TSP50 Batch Arithmetic, and Adam Integration (`Sections 7.3 & 8`)**:
   - `Papers.arxiv_2303_13117.minibatchMean`,
     `Papers.arxiv_2303_13117.mean_minibatchMean_eq_batchMean`: exact unbiased
     partition of `K * m` step transitions into `K` disjoint minibatches of size `m` via
     `finProdFinEquiv`.
   - `Papers.arxiv_2303_13117.rlorTSP50BatchEnvs`,
     `Papers.arxiv_2303_13117.rlorTSP50RolloutSteps`,
     `Papers.arxiv_2303_13117.rlorTSP50NumMinibatches`,
     `Papers.arxiv_2303_13117.rlorTSP50MinibatchSize`,
     `Papers.arxiv_2303_13117.rlorTSP50Batch_arithmetic`: verification of `1024 * 51 = 52224` and
     `8 * 6528 = 1024 * 51`.
   - `Papers.arxiv_2303_13117.rlorAdamParams`,
     `Papers.arxiv_2303_13117.rlorAdamParams_isAdmissible`,
     `Papers.arxiv_2303_13117.rlorAdamParams_step_zero`,
     `Papers.arxiv_2303_13117.rlorAdamParams_init_step_lt`:
     integration with `Optimization.AdamParams` (`η = 10⁻³` without weight decay), zero-gradient
     stationarity, and strict first-step movement `< 1 / 1000`.
2. **Combined RLOR Forward and Encoder Efficiency Calculus (`Sections 7.2, 7.4 & 7.5`)**:
   - `Papers.arxiv_2303_13117.rlorNaiveEncoderCalls`,
     `Papers.arxiv_2303_13117.rlorCachedEncoderCalls`,
     `Papers.arxiv_2303_13117.rlorCombinedEncoderCalls`,
     `Papers.arxiv_2303_13117.rlorCachedSavingFraction`,
     `Papers.arxiv_2303_13117.rlorCachedSavingFraction_eq`,
     `Papers.arxiv_2303_13117.rlorCombinedSavingFraction`:
     encoder invocation counts across `M` instances, `N` trajectories per instance, and horizon `T`
     steps (`M * N * T`, `M * N`, `M`).
   - `Papers.arxiv_2303_13117.rlorCombinedForward_eq_refactoredStepForward`: exact output
     equivalence between
     evaluating `backboneEncode` once per instance `m` with `parallelDecodeProbs` /
     `parallelDecodeCritic` across `(j, t)` and evaluating `refactoredStepForward` at every step.
   - `Papers.arxiv_2303_13117.rlorCombinedSavingFraction_eq`,
     `Papers.arxiv_2303_13117.rlorCombinedSavingFraction_rlor50`:
     exact encoder-call reduction ratio `1 - 1 / ((N * T : ℕ) : ℝ)` (`2549 / 2550` at
     `M = 1024, N = 50, T = 51`, comparing `1024` vs `2611200` encoder calls).
3. **End-to-End Refactored Attention–Actor–Critic Pipeline on TSP and CVRP
   (`Sections 1, 3, 4, 5 & Appendix B.2`)**:
   - `Papers.arxiv_2303_13117.tspNodeCoordEmbed`, `Papers.arxiv_2303_13117.attentionTSPContext`,
     `Papers.arxiv_2303_13117.attentionTSPRolloutState`,
     `Papers.arxiv_2303_13117.attentionTSPStepProb`,
     `Papers.arxiv_2303_13117.attentionTSPRolloutProb`,
     `Papers.arxiv_2303_13117.attentionTSPExpectedLength`.
   - `Papers.arxiv_2303_13117.sum_attentionTSPStepProb_eq_one`,
     `Papers.arxiv_2303_13117.attentionTSPRolloutProb_pos_iff_bijective`,
     `Papers.arxiv_2303_13117.attentionTSPRolloutProb_eq_zero_of_not_bijective`,
     `Papers.arxiv_2303_13117.sum_perm_attentionTSPRolloutProb_eq_one`,
     `Papers.arxiv_2303_13117.attentionTSPStepProb_comp_perm`,
     `Papers.arxiv_2303_13117.attentionTSPRolloutProb_comp_perm`,
     `Papers.arxiv_2303_13117.attentionTSPExpectedLength_comp_perm`,
     `Papers.arxiv_2303_13117.tspOptLength_le_attentionTSPExpectedLength`: characterization of
     positive-mass
     rollouts as Hamiltonian permutations `Equiv.Perm (Fin n)`, exact probability normalization `1`
     on `Equiv.Perm (Fin n)`, and end-to-end $S_n$-permutation invariance of expected tour length.
   - `Papers.arxiv_2303_13117.cvrpNodeStaticEmbed`,
     `Papers.arxiv_2303_13117.cvrpDynamicNodeFeat`,
     `Papers.arxiv_2303_13117.attentionCVRPContext`,
     `Papers.arxiv_2303_13117.attentionCVRPStepDist`,
     `Papers.arxiv_2303_13117.attentionCVRPStepPMF`,
     `Papers.arxiv_2303_13117.mem_support_attentionCVRPStepPMF_iff`,
     `Papers.arxiv_2303_13117.attentionCVRP_support_rollout_terminates`: capacity-feasible `PMF
     (Fin (n + 1))`
     support and `≤ 2 * n`-step completion for admissible CVRP instances.
4. **Section 8 Speedups, Optimality-Gap Comparisons, and Joint Intended-Domain Non-Vacuity**:
   - `Papers.arxiv_2303_13117.rlorSpeedupRatio`, `Papers.arxiv_2303_13117.rlorSpeedupRatio_gt`,
     `Papers.arxiv_2303_13117.rlorSpeedupRatio_headlines`,
     `Papers.arxiv_2303_13117.rlorSection8_optimalityGaps`:
     training speedup inequalities (`25 / 3 > 8`, `50 / 14 > 3`) and `Optimization.optimalityGap`
     orderings for TSP50 and CVRP50.
   - `Papers.arxiv_2303_13117.rlorWitnessTSP3`, `Papers.arxiv_2303_13117.rlorTSP4Weights`,
     `Papers.arxiv_2303_13117.rlorCVRP3Weights`, `Papers.arxiv_2303_13117.rlorTSP3StepProb`,
     `Papers.arxiv_2303_13117.rlorTSP3StepReward`,
     `Papers.arxiv_2303_13117.rlor_intended_domain_joint_nonvacuity`: unified non-vacuity and
     Equation (3)
     Euclidean-TSP discrepancy theorem instantiating the full pipeline on `benchmarkTSP4`,
     `benchmarkCVRP3`, `rlorTSP4Weights`, `rlorCVRP3Weights`, `rlorAdamParams`, `ppoClippedTerm`,
     and `rlorWitnessTSP3`.

## Source correspondence

In `main.tex` (`arXiv:2303.13117v1`):
- Section 1 ( preceding prose, lines 66 & 77):
  `Papers.arxiv_2303_13117.attentionTSPExpectedLength_comp_perm`,
  `Papers.arxiv_2303_13117.rlorSpeedupRatio_headlines`.
- Section 3 and Appendix B.2:
  `Papers.arxiv_2303_13117.attentionTSPContext`, `Papers.arxiv_2303_13117.attentionTSPStepProb`,
  `Papers.arxiv_2303_13117.cvrpDynamicNodeFeat`, `Papers.arxiv_2303_13117.attentionCVRPContext`,
  `Papers.arxiv_2303_13117.attentionCVRPStepPMF`,
  `Papers.arxiv_2303_13117.attentionCVRP_support_rollout_terminates`.
- Section 4.2: Euclidean-TSP Equation (3) gradient witness inside
  `Papers.arxiv_2303_13117.rlor_intended_domain_joint_nonvacuity`.
- Sections 7.2–7.5: `Papers.arxiv_2303_13117.minibatchMean`,
  `Papers.arxiv_2303_13117.mean_minibatchMean_eq_batchMean`,
  `Papers.arxiv_2303_13117.rlorTSP50Batch_arithmetic`,
  `Papers.arxiv_2303_13117.rlorCombinedForward_eq_refactoredStepForward`,
  `Papers.arxiv_2303_13117.rlorCombinedSavingFraction_rlor50`.
- Section 8: `Papers.arxiv_2303_13117.rlorAdamParams`,
  `Papers.arxiv_2303_13117.rlorAdamParams_isAdmissible`,
  `Papers.arxiv_2303_13117.rlorSpeedupRatio_headlines`,
  `Papers.arxiv_2303_13117.rlorSection8_optimalityGaps`,
  `Papers.arxiv_2303_13117.rlor_intended_domain_joint_nonvacuity`.

## Formalization Notes

- For Equation (3) ( in Section 4.2), on a 3-city Euclidean TSP instance
  (`rlorWitnessTSP3`, horizon `T + 1 = 3` steps, `T = 2`), the exact policy gradient
  `∇_θ J(θ | rlorWitnessTSP3)` is strictly nonzero at `θ = 0` (`(2 * √5) / 27 > 0`), so dividing
  by `T + 1 = 3` in the uniform-step expectation `stepwiseUniformExpectation` strictly differs from
  `∇_θ J(0 | rlorWitnessTSP3)` (`Papers.arxiv_2303_13117.rlor_intended_domain_joint_nonvacuity`).
- In Section 8 (`Table 3` / `Table 4`), reported TSP50 and CVRP50 route lengths (`5.69`, `5.71`,
  `5.79`, `5.80`, `5.83`, and `10.38`, `10.82`, `10.91`, `10.98`) are empirical measurements rounded
  to two decimal places; `Papers.arxiv_2303_13117.rlorSection8_optimalityGaps` formalizes the
  exact
  `Optimization.optimalityGap` monotonicity relations among those reported values.
-/

@[expose] public section

namespace Papers.arxiv_2303_13117

open PaperLib
open scoped BigOperators

/-! ### 1. Minibatch Partitioning, TSP50 Batch Arithmetic, Adam (`Sections 7.3 & 8`) -/

section MinibatchPartition

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Minibatch empirical mean `(1 / m) • ∑ j : Fin m, g k j` over the `k`-th minibatch of size `m`
(`Section 7.3`, line 304). -/
noncomputable def minibatchMean {K m : ℕ} (g : Fin K → Fin m → V) (k : Fin K) : V :=
  (1 / (m : ℝ)) • ∑ j : Fin m, g k j

lemma minibatchMean_def {K m : ℕ} (g : Fin K → Fin m → V) (k : Fin K) :
    minibatchMean g k = (1 / (m : ℝ)) • ∑ j : Fin m, g k j := rfl

@[simp, grind =] lemma minibatchMean_apply {K m : ℕ} (g : Fin K → Fin m → V) (k : Fin K) :
    minibatchMean g k = (1 / (m : ℝ)) • ∑ j : Fin m, g k j := rfl

/-- Exact unbiasedness / partition identity (`Section 7.3`): averaging the `K` minibatch means
`minibatchMean g k` recovers the global batch mean over `Fin (K * m)` indexed via
`finProdFinEquiv.symm` whenever `0 < K` and `0 < m`. -/
theorem mean_minibatchMean_eq_batchMean {K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (g : Fin K → Fin m → V) :
    (1 / (K : ℝ)) • ∑ k : Fin K, minibatchMean g k =
      (1 / ((K * m : ℕ) : ℝ)) •
        ∑ idx : Fin (K * m), g (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_eq :
      (∑ k : Fin K, ∑ j : Fin m, g k j) =
        ∑ idx : Fin (K * m), g (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin K × Fin m ↦ g p.1 p.2)
      (fun idx : Fin (K * m) ↦ g (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
      fun p ↦ by simp
  simp only [minibatchMean_apply, ← Finset.smul_sum, smul_smul, Nat.cast_mul]
  rw [hsum_eq, show (1 / (K : ℝ)) * (1 / (m : ℝ)) = 1 / ((K : ℝ) * (m : ℝ)) by
    field_simp [hK_ne, hm_ne]]

end MinibatchPartition

section TSP50BatchAndAdam

/-- Number of parallel environment instances collected per TSP50 PPO batch (`Section 7.3`,
line 304). -/
def rlorTSP50BatchEnvs : ℕ := 1024

/-- Rollout steps collected per TSP50 environment instance (`Section 7.3`, line 304). -/
def rlorTSP50RolloutSteps : ℕ := 51

/-- Number of minibatches per TSP50 PPO batch (`Section 7.3`, line 304). -/
def rlorTSP50NumMinibatches : ℕ := 8

/-- Minibatch size `6528` for TSP50 PPO training (`Section 7.3`, line 304). -/
def rlorTSP50MinibatchSize : ℕ := 6528

/-- Exact TSP50 PPO batch decomposition identities: `1024 * 51 = 52224` total step transitions
partitioned evenly into `8` minibatches of size `6528`. -/
theorem rlorTSP50Batch_arithmetic :
    rlorTSP50BatchEnvs * rlorTSP50RolloutSteps = 52224 ∧
      rlorTSP50NumMinibatches * rlorTSP50MinibatchSize =
        rlorTSP50BatchEnvs * rlorTSP50RolloutSteps := by
  decide

/-- Adam optimizer hyperparameters used in RLOR (`Section 8`, line 365: learning rate
`η = 10⁻³` without weight decay, standard Kingma–Ba momentum parameters). -/
noncomputable def rlorAdamParams : Optimization.AdamParams where
  lr := 1 / 1000
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := 1 / 10 ^ 8

theorem rlorAdamParams_def :
    rlorAdamParams =
      { lr := 1 / 1000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 10 ^ 8 } := rfl

@[simp, grind =] theorem rlorAdamParams_lr : rlorAdamParams.lr = 1 / 1000 := rfl
@[simp, grind =] theorem rlorAdamParams_beta1 : rlorAdamParams.beta1 = 9 / 10 := rfl
@[simp, grind =] theorem rlorAdamParams_beta2 : rlorAdamParams.beta2 = 999 / 1000 := rfl
@[simp, grind =] theorem rlorAdamParams_eps : rlorAdamParams.eps = 1 / 10 ^ 8 := rfl

/-- `Papers.arxiv_2303_13117.rlorAdamParams` satisfies `Optimization.AdamParams.IsAdmissible`. -/
theorem rlorAdamParams_isAdmissible : rlorAdamParams.IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff]
  norm_num [rlorAdamParams_lr, rlorAdamParams_beta1, rlorAdamParams_beta2, rlorAdamParams_eps]

/-- Zero-gradient stationarity of RLOR's Adam step when `st.firstMoment i = 0` and `g i = 0`. -/
theorem rlorAdamParams_step_zero {ι : Type*} (st : Optimization.AdamState ι) (g : ι → ℝ)
    (i : ι) (hm : st.firstMoment i = 0) (hg : g i = 0) :
    (Optimization.adamStep rlorAdamParams st g).params i = st.params i :=
  Optimization.adamStep_params_of_zero rlorAdamParams st g i hm hg

/-- Strict first-step movement under `rlorAdamParams`: from `AdamState.init θ₀` with nonzero
gradient coordinate `g i ≠ 0`, coordinate `i` moves strictly by `0 < |θ₁ i - θ₀ i| < 1 / 1000`. -/
theorem rlorAdamParams_init_step_lt {ι : Type*} (θ₀ g : ι → ℝ) (i : ι) (hg : g i ≠ 0) :
    0 < |(Optimization.adamStep rlorAdamParams (Optimization.AdamState.init θ₀) g).params i -
        θ₀ i| ∧
      |(Optimization.adamStep rlorAdamParams (Optimization.AdamState.init θ₀) g).params i -
        θ₀ i| < 1 / 1000 := by
  have hadm := rlorAdamParams_isAdmissible
  refine ⟨?_, ?_⟩
  · rw [Optimization.abs_adamStep_init_params_sub rlorAdamParams θ₀ g i hadm]
    have hgi_pos : 0 < |g i| := abs_pos.mpr hg
    have hden_pos : 0 < |g i| + rlorAdamParams.eps := add_pos hgi_pos hadm.eps_pos
    exact div_pos (mul_pos hadm.lr_pos hgi_pos) hden_pos
  · simpa [rlorAdamParams_lr] using
      Optimization.abs_adamStep_init_params_sub_lt rlorAdamParams θ₀ g i hadm

end TSP50BatchAndAdam

/-! ### 2. Combined RLOR Forward and Encoder Efficiency Calculus (`Sections 7.2, 7.4 & 7.5`) -/

section EfficiencyCalculus

/-- Number of encoder forward passes in naive step-by-step RL platform execution across `M`
instances, `N` trajectories per instance, and horizon `T` steps (`Section 3.1`, line 140). -/
def rlorNaiveEncoderCalls (M N T : ℕ) : ℕ := M * N * T

theorem rlorNaiveEncoderCalls_def (M N T : ℕ) : rlorNaiveEncoderCalls M N T = M * N * T := rfl

/-- Number of encoder forward passes with cached encoder but without cross-trajectory sharing
(`Section 7.2`, line 301). -/
def rlorCachedEncoderCalls (M N : ℕ) : ℕ := M * N

theorem rlorCachedEncoderCalls_def (M N : ℕ) : rlorCachedEncoderCalls M N = M * N := rfl

/-- Number of encoder forward passes with combined cached encoder, parallel decoding, and `M × N`
bi-level environment vectorization (`Sections 7.2, 7.4 & 7.5`): `backboneEncode` runs once per
problem instance. -/
def rlorCombinedEncoderCalls (M : ℕ) : ℕ := M

theorem rlorCombinedEncoderCalls_def (M : ℕ) : rlorCombinedEncoderCalls M = M := rfl

/-- Fraction of encoder forward calls saved by caching across `T` rollout steps without
trajectory sharing. -/
noncomputable def rlorCachedSavingFraction (M N T : ℕ) : ℝ :=
  ((rlorNaiveEncoderCalls M N T : ℝ) - (rlorCachedEncoderCalls M N : ℝ)) /
    (rlorNaiveEncoderCalls M N T : ℝ)

theorem rlorCachedSavingFraction_def (M N T : ℕ) :
    rlorCachedSavingFraction M N T =
      ((rlorNaiveEncoderCalls M N T : ℝ) - (rlorCachedEncoderCalls M N : ℝ)) /
        (rlorNaiveEncoderCalls M N T : ℝ) := rfl

/-- Exact cached-only encoder saving ratio `1 - 1 / T` for `0 < M`, `0 < N`, `0 < T`. -/
theorem rlorCachedSavingFraction_eq {M N T : ℕ} (hM : 0 < M) (hN : 0 < N) (hT : 0 < T) :
    rlorCachedSavingFraction M N T = 1 - 1 / (T : ℝ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [rlorCachedSavingFraction_def, rlorNaiveEncoderCalls_def, rlorCachedEncoderCalls_def]
  push_cast
  field_simp

/-- Fraction of encoder forward calls saved by combined cached encoder, parallel decoding, and
`M × N` bi-level environment vectorization (`Sections 7.2, 7.4 & 7.5`). -/
noncomputable def rlorCombinedSavingFraction (M N T : ℕ) : ℝ :=
  ((rlorNaiveEncoderCalls M N T : ℝ) - (rlorCombinedEncoderCalls M : ℝ)) /
    (rlorNaiveEncoderCalls M N T : ℝ)

theorem rlorCombinedSavingFraction_def (M N T : ℕ) :
    rlorCombinedSavingFraction M N T =
      ((rlorNaiveEncoderCalls M N T : ℝ) - (rlorCombinedEncoderCalls M : ℝ)) /
        (rlorNaiveEncoderCalls M N T : ℝ) := rfl

/-- Exact combined encoder saving ratio `1 - 1 / ((N * T : ℕ) : ℝ)` for `0 < M`, `0 < N`,
`0 < T`. -/
theorem rlorCombinedSavingFraction_eq {M N T : ℕ} (hM : 0 < M) (hN : 0 < N) (hT : 0 < T) :
    rlorCombinedSavingFraction M N T = 1 - 1 / ((N * T : ℕ) : ℝ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [rlorCombinedSavingFraction_def, rlorNaiveEncoderCalls_def, rlorCombinedEncoderCalls_def]
  push_cast
  field_simp

/-- RLOR TSP50 benchmark instantiation (`M = 1024, N = 50, T = 51`): combined caching, parallel
decoding, and bi-level vectorization reduces encoder calls from `2611200` to `1024`, saving
`2549 / 2550` (`> 99.96%`). -/
theorem rlorCombinedSavingFraction_rlor50 :
    rlorNaiveEncoderCalls 1024 50 51 = 2611200 ∧
      rlorCombinedEncoderCalls 1024 = 1024 ∧
      rlorCombinedSavingFraction 1024 50 51 = 2549 / 2550 := by
  refine ⟨by decide, rfl, ?_⟩
  rw [rlorCombinedSavingFraction_eq (by decide) (by decide) (by decide)]
  norm_num

/-- **Combined Cached Encoder + Parallel Decoding + Bi-Level Vectorization Equivalence
(`Sections 7.2, 7.4 & 7.5`)**: computing `h_m := backboneEncode W act (loc m)` once per problem
instance `m : Fin M` and running `parallelDecodeProbs` and `parallelDecodeCritic` at each step
`t : Fin T` reproduces `refactoredStepForward W act (loc m) (query m j t) (mask m j t)` identically
for every `(m, j, t)`. -/
theorem rlorCombinedForward_eq_refactoredStepForward
    {M N T n numHeads dStatic dModel dCtx dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads dStatic dModel dCtx dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (loc : Fin M → Fin n → Fin dStatic → ℝ)
    (query : Fin M → Fin N → Fin T → Fin dCtx → ℝ)
    (mask : Fin M → Fin N → Fin T → Fin n → Bool) (m : Fin M) (j : Fin N) (t : Fin T) :
    let hEnc : Fin M → Fin n → Fin dModel → ℝ :=
      fun m' ↦ backboneEncode W act (loc m')
    (parallelDecodeProbs W.decoder W.clipBound (hEnc m)
        (fun r ↦ query m r t) (fun r ↦ mask m r t) j,
      parallelDecodeCritic W act (hEnc m)
        (fun r ↦ query m r t) (fun r ↦ mask m r t) j) =
      refactoredStepForward W act (loc m) (query m j t) (mask m j t) := by
  dsimp only
  rw [parallelDecodeProbs_eq_single, parallelDecodeCritic_eq_single, refactoredStepForward_eq]
  rfl

end EfficiencyCalculus

/-! ### 3. End-to-End Refactored Attention–Actor–Critic Pipeline on TSP and CVRP
(`Sections 1, 3, 4, 5 & Appendix B.2`) -/

section AttentionTSPPipeline

/-- Extract static 2D coordinate embeddings `Fin n → Fin 2 → ℝ` from planar Euclidean cities
`loc : Fin n → EuclideanSpace ℝ (Fin 2)`. -/
def tspNodeCoordEmbed {n : ℕ} (loc : Fin n → EuclideanSpace ℝ (Fin 2)) : Fin n → Fin 2 → ℝ :=
  fun i c ↦ (loc i).ofLp c

lemma tspNodeCoordEmbed_def {n : ℕ} (loc : Fin n → EuclideanSpace ℝ (Fin 2)) :
    tspNodeCoordEmbed loc = fun i c ↦ (loc i).ofLp c := rfl

@[simp, grind =] lemma tspNodeCoordEmbed_apply {n : ℕ}
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (c : Fin 2) :
    tspNodeCoordEmbed loc i c = (loc i).ofLp c := rfl

@[simp, grind =] lemma tspNodeCoordEmbed_comp {n : ℕ}
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin n)) :
    tspNodeCoordEmbed (loc ∘ σ) = tspNodeCoordEmbed loc ∘ σ := rfl

/-- Concatenates two `Fin d → ℝ` vectors into `Fin (2 * d) → ℝ`. -/
def finPairAppend {d : ℕ} (a b : Fin d → ℝ) : Fin (2 * d) → ℝ :=
  Fin.append a b ∘ Fin.cast (by omega)

/-- Concatenates `Fin d → ℝ` and `Fin (2 * d) → ℝ` into `Fin (3 * d) → ℝ`. -/
def finTripleAppend {d : ℕ} (a : Fin d → ℝ) (bc : Fin (2 * d) → ℝ) :
    Fin (3 * d) → ℝ :=
  Fin.append a bc ∘ Fin.cast (by omega)

/-- Construct the `3 * dModel`-dimensional TSP decoder context vector
`[graphMeanEmbed h, h_last, h_first]` when `st.isInitial = false`, and
`[graphMeanEmbed h, initPlaceholder]` when `st.isInitial = true`
(`Section 5.2`, lines 251–253; `Appendix B.2`, lines 725–732). -/
noncomputable def attentionTSPContext {n dModel : ℕ} (h : Fin n → Fin dModel → ℝ) (st : TSPState n)
    (initPlaceholder : Fin (2 * dModel) → ℝ) : Fin (3 * dModel) → ℝ :=
  finTripleAppend (graphMeanEmbed h)
    (if st.isInitial then initPlaceholder else finPairAppend (h st.lastNode) (h st.firstNode))

lemma attentionTSPContext_def {n dModel : ℕ} (h : Fin n → Fin dModel → ℝ) (st : TSPState n)
    (initPlaceholder : Fin (2 * dModel) → ℝ) :
    attentionTSPContext h st initPlaceholder =
      finTripleAppend (graphMeanEmbed h)
        (if st.isInitial then initPlaceholder
         else finPairAppend (h st.lastNode) (h st.firstNode)) := rfl

@[simp, grind =] theorem attentionTSPContext_of_isInitial {n dModel : ℕ}
    (h : Fin n → Fin dModel → ℝ) {st : TSPState n} (hst : st.isInitial = true)
    (initPlaceholder : Fin (2 * dModel) → ℝ) :
    attentionTSPContext h st initPlaceholder =
      finTripleAppend (graphMeanEmbed h) initPlaceholder := by
  simp [attentionTSPContext_def, hst]

@[simp, grind =] theorem attentionTSPContext_of_isInitial_eq_false {n dModel : ℕ}
    (h : Fin n → Fin dModel → ℝ) {st : TSPState n} (hst : st.isInitial = false)
    (initPlaceholder : Fin (2 * dModel) → ℝ) :
    attentionTSPContext h st initPlaceholder =
      finTripleAppend (graphMeanEmbed h) (finPairAppend (h st.lastNode) (h st.firstNode)) := by
  simp [attentionTSPContext_def, hst]

/-- Extend a finite prefix `pref : Fin t → Fin n` by default `0` beyond `t` for `tspRolloutState`.
-/
def tspPrefixSeq {n : ℕ} [NeZero n] {t : ℕ} (pref : Fin t → Fin n) : ℕ → Fin n :=
  fun k ↦ if hk : k < t then pref ⟨k, hk⟩ else 0

/-- TSP state reached after following a finite action prefix `pref : Fin t → Fin n` from
`tspInitState n` for `t` steps. -/
def attentionTSPRolloutState {n : ℕ} [NeZero n] {t : ℕ} (pref : Fin t → Fin n) : TSPState n :=
  tspRolloutState n (tspPrefixSeq pref) t

lemma attentionTSPRolloutState_def {n : ℕ} [NeZero n] {t : ℕ} (pref : Fin t → Fin n) :
    attentionTSPRolloutState pref = tspRolloutState n (tspPrefixSeq pref) t := rfl

private lemma tspRolloutState_visited_eq_image {n : ℕ} [NeZero n] (u : ℕ → Fin n) :
    ∀ k : ℕ, (tspRolloutState n u k).visited = (Finset.range k).image u
  | 0 => by simp
  | k + 1 => by
    rw [tspRolloutState_succ, tspNextState_visited, tspRolloutState_visited_eq_image u k,
      Finset.range_add_one, Finset.image_insert]

private lemma attentionTSPRolloutState_visited_eq_image {n : ℕ} [NeZero n] {t : ℕ}
    (pref : Fin t → Fin n) :
    (attentionTSPRolloutState pref).visited = Finset.univ.image pref := by
  rw [attentionTSPRolloutState_def, tspRolloutState_visited_eq_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hk⟩, by simpa [tspPrefixSeq, hk] using hkx⟩,
    fun ⟨k, hkx⟩ ↦ ⟨k.val, k.isLt, by simpa [tspPrefixSeq, k.isLt] using hkx⟩⟩

private lemma attentionTSPRolloutState_isInitial {n : ℕ} [NeZero n] {t : ℕ}
    (pref : Fin t → Fin n) :
    (attentionTSPRolloutState pref).isInitial = decide (t = 0) := by
  rw [attentionTSPRolloutState_def, tspRolloutState_isInitial]

private lemma attentionTSPRolloutState_firstNode_of_pos {n : ℕ} [NeZero n] {t : ℕ}
    (ht : 0 < t) (pref : Fin t → Fin n) :
    (attentionTSPRolloutState pref).firstNode = pref ⟨0, ht⟩ := by
  rw [attentionTSPRolloutState_def, tspRolloutState_firstNode_of_pos n _ ht]
  simp [tspPrefixSeq, ht]

private lemma attentionTSPRolloutState_lastNode_of_pos {n : ℕ} [NeZero n] {t : ℕ}
    (ht : 0 < t) (pref : Fin t → Fin n) :
    (attentionTSPRolloutState pref).lastNode = pref ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [attentionTSPRolloutState_def, tspRolloutState_lastNode_succ]
  simp [tspPrefixSeq]

private lemma attentionTSPRolloutState_comp_perm {n : ℕ} [NeZero n] {t : ℕ}
    (pref : Fin t → Fin n) (σ : Equiv.Perm (Fin n)) :
    (attentionTSPRolloutState (fun k ↦ σ (pref k))).visited =
      (attentionTSPRolloutState pref).visited.image σ ∧
    (attentionTSPRolloutState (fun k ↦ σ (pref k))).isInitial =
      (attentionTSPRolloutState pref).isInitial ∧
    (0 < t → (attentionTSPRolloutState (fun k ↦ σ (pref k))).firstNode =
      σ (attentionTSPRolloutState pref).firstNode) ∧
    (0 < t → (attentionTSPRolloutState (fun k ↦ σ (pref k))).lastNode =
      σ (attentionTSPRolloutState pref).lastNode) := by
  refine ⟨?_, ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [attentionTSPRolloutState_visited_eq_image, attentionTSPRolloutState_visited_eq_image,
      Finset.image_image]
    rfl
  · rw [attentionTSPRolloutState_isInitial, attentionTSPRolloutState_isInitial]
  · rw [attentionTSPRolloutState_firstNode_of_pos ht, attentionTSPRolloutState_firstNode_of_pos ht]
  · rw [attentionTSPRolloutState_lastNode_of_pos ht, attentionTSPRolloutState_lastNode_of_pos ht]

private lemma tspMask_attentionTSPRolloutState_comp_perm {n : ℕ} [NeZero n] {t : ℕ}
    (pref : Fin t → Fin n) (σ : Equiv.Perm (Fin n)) :
    tspMask (attentionTSPRolloutState pref) ∘ σ =
      tspMask (attentionTSPRolloutState (fun k ↦ σ.symm (pref k))) := by
  funext i
  rw [Function.comp_apply, tspMask_apply, tspMask_apply,
    (attentionTSPRolloutState_comp_perm pref σ.symm).1]
  refine decide_eq_decide.mpr ?_
  simp only [Finset.mem_image]
  exact ⟨fun hi ↦ ⟨σ i, hi, σ.symm_apply_apply i⟩,
    fun ⟨x, hx, hxi⟩ ↦ by simpa [← hxi] using hx⟩

private lemma attentionTSPContext_comp_perm {n dModel : ℕ} [NeZero n]
    (h : Fin n → Fin dModel → ℝ) (initP : Fin (2 * dModel) → ℝ)
    {t : ℕ} (pref : Fin t → Fin n) (σ : Equiv.Perm (Fin n)) :
    attentionTSPContext (h ∘ σ) (attentionTSPRolloutState (fun k ↦ σ.symm (pref k))) initP =
      attentionTSPContext h (attentionTSPRolloutState pref) initP := by
  have hcomp := attentionTSPRolloutState_comp_perm pref σ.symm
  cases hinit : (attentionTSPRolloutState pref).isInitial
  · have hinit' : (attentionTSPRolloutState (fun k ↦ σ.symm (pref k))).isInitial = false :=
      hcomp.2.1.trans hinit
    have ht : 0 < t := by
      have hd : decide (t = 0) = false := by
        simpa [attentionTSPRolloutState_isInitial] using hinit
      have hne : t ≠ 0 := of_decide_eq_false hd
      exact Nat.pos_of_ne_zero hne
    rw [attentionTSPContext_of_isInitial_eq_false (h ∘ σ) hinit',
      attentionTSPContext_of_isInitial_eq_false h hinit,
      graphMeanEmbed_comp_perm, hcomp.2.2.1 ht, hcomp.2.2.2 ht]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  · have hinit' : (attentionTSPRolloutState (fun k ↦ σ.symm (pref k))).isInitial = true :=
      hcomp.2.1.trans hinit
    rw [attentionTSPContext_of_isInitial (h ∘ σ) hinit',
      attentionTSPContext_of_isInitial h hinit, graphMeanEmbed_comp_perm]

/-- Autoregressive Attention-TSP step probability `p_t(a | prefix)` induced by refactored
weights `W`, activation `act`, initial placeholder `initP`, and city coordinates `loc`. -/
noncomputable def attentionTSPStepProb
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (t : Fin n) (pref : Fin t.val → Fin n)
    (a : Fin n) : ℝ :=
  let h := backboneEncode W act (tspNodeCoordEmbed loc)
  let st := attentionTSPRolloutState pref
  let qCtx := attentionTSPContext h st initP
  decoderProbs W.decoder W.clipBound h qCtx (tspMask st) a

lemma attentionTSPStepProb_def
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (t : Fin n) (pref : Fin t.val → Fin n)
    (a : Fin n) :
    attentionTSPStepProb W act initP loc t pref a =
      let h := backboneEncode W act (tspNodeCoordEmbed loc)
      let st := attentionTSPRolloutState pref
      let qCtx := attentionTSPContext h st initP
      decoderProbs W.decoder W.clipBound h qCtx (tspMask st) a := rfl

lemma attentionTSPStepProb_eq_actorDist
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (t : Fin n) (pref : Fin t.val → Fin n) :
    attentionTSPStepProb W act initP loc t pref =
      actorDist W act (tspNodeCoordEmbed loc)
        (attentionTSPContext (backboneEncode W act (tspNodeCoordEmbed loc))
          (attentionTSPRolloutState pref) initP)
        (tspMask (attentionTSPRolloutState pref)) := rfl

/-- Autoregressive probability of a city sequence `π : Fin n → Fin n` under the refactored
Attention-TSP policy. -/
noncomputable def attentionTSPRolloutProb
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Fin n → Fin n) : ℝ :=
  rolloutProb (attentionTSPStepProb W act initP loc) π

lemma attentionTSPRolloutProb_def
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Fin n → Fin n) :
    attentionTSPRolloutProb W act initP loc π =
      rolloutProb (attentionTSPStepProb W act initP loc) π := rfl

/-- Every Attention-TSP step probability is nonnegative. -/
theorem attentionTSPStepProb_nonneg
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (t : Fin n) (pref : Fin t.val → Fin n)
    (a : Fin n) : 0 ≤ attentionTSPStepProb W act initP loc t pref a := by
  rw [attentionTSPStepProb_def]
  dsimp only
  rw [decoderProbs_def]
  exact maskedSoftmax_nonneg _ _ a

/-- Every Attention-TSP rollout probability is nonnegative. -/
theorem attentionTSPRolloutProb_nonneg
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Fin n → Fin n) :
    0 ≤ attentionTSPRolloutProb W act initP loc π :=
  rolloutProb_nonneg (attentionTSPStepProb_nonneg W act initP loc) π

/-- At every step `t : Fin n`, there exists an unvisited city, so `attentionTSPStepProb`
sums to `1` over `Fin n`. -/
theorem sum_attentionTSPStepProb_eq_one
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (t : Fin n) (pref : Fin t.val → Fin n) :
    ∑ a : Fin n, attentionTSPStepProb W act initP loc t pref a = 1 := by
  have hfn : (fun a ↦ attentionTSPStepProb W act initP loc t pref a) =
      attentionTSPStepProb W act initP loc t pref := rfl
  simp_rw [hfn, attentionTSPStepProb_eq_actorDist, actorDist_def, decoderProbs_def]
  refine sum_maskedSoftmax_eq_one _ _ ?_
  have hcard :
      (attentionTSPRolloutState pref).visited.card < (Finset.univ : Finset (Fin n)).card := by
    rw [attentionTSPRolloutState_visited_eq_image, Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_image_le.trans (by simp)).trans_lt t.isLt
  have hne : (attentionTSPRolloutState pref).visited ≠ Finset.univ := fun h ↦ by
    rw [h] at hcard; exact lt_irrefl _ hcard
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a ∉ (attentionTSPRolloutState pref).visited := by
    by_contra hnone
    push Not at hnone
    exact hne (Finset.eq_univ_of_forall hnone)
  exact ⟨a, (tspMask_eq_false_iff _ a).mpr ha⟩

/-- **Positivity Characterization (`Sections 3 & 5.2`)**: a sequence `π : Fin n → Fin n`
receives strictly positive rollout probability under `attentionTSPStepProb` **if and only if**
`π` is a valid Hamiltonian permutation (`Function.Bijective π`). -/
theorem attentionTSPRolloutProb_pos_iff_bijective
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Fin n → Fin n) :
    0 < attentionTSPRolloutProb W act initP loc π ↔ Function.Bijective π := by
  have hstep_pos : ∀ (t : Fin n) (pref : Fin t.val → Fin n) (a : Fin n),
      0 < attentionTSPStepProb W act initP loc t pref a ↔
        tspMask (attentionTSPRolloutState pref) a = false := fun t pref a ↦ by
    rw [attentionTSPStepProb_def]
    dsimp only
    rw [decoderProbs_def]
    exact maskedSoftmax_pos_iff _ _ a
  have hprod_pos :
      0 < attentionTSPRolloutProb W act initP loc π ↔
        ∀ t : Fin n, 0 < attentionTSPStepProb W act initP loc t
          (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) := by
    rw [attentionTSPRolloutProb_def, rolloutProb_apply]
    refine ⟨fun hprod t ↦ ?_, fun hall ↦ Finset.prod_pos fun t _ ↦ hall t⟩
    by_contra hle
    have h0 : attentionTSPStepProb W act initP loc t
        (fun k ↦ π ⟨k.val, lt_trans k.isLt t.isLt⟩) (π t) = 0 :=
      le_antisymm (not_lt.mp hle) (attentionTSPStepProb_nonneg W act initP loc t _ (π t))
    have hprod0 : (∏ s : Fin n,
        attentionTSPStepProb W act initP loc s
          (fun k ↦ π ⟨k.val, lt_trans k.isLt s.isLt⟩) (π s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) h0
    linarith
  rw [hprod_pos]
  simp_rw [hstep_pos, tspMask_eq_false_iff, attentionTSPRolloutState_visited_eq_image,
    Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  have hinj_iff : (∀ (t : Fin n) (x : Fin t.val), π ⟨x.val, lt_trans x.isLt t.isLt⟩ ≠ π t) ↔
      Function.Injective π := by
    refine ⟨fun h i j hij ↦ ?_, fun hinj t k hkt ↦ ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact h j ⟨i.val, hlt⟩ hij
      · exact h i ⟨j.val, hlt⟩ hij.symm
    · have heq := hinj hkt
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact absurd hval k.isLt.ne
  exact hinj_iff.trans (Finite.injective_iff_bijective)

/-- Non-Hamiltonian sequences receive exact probability `0` under `attentionTSPRolloutProb`. -/
theorem attentionTSPRolloutProb_eq_zero_of_not_bijective
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) {π : Fin n → Fin n}
    (hnot : ¬ Function.Bijective π) :
    attentionTSPRolloutProb W act initP loc π = 0 :=
  le_antisymm (not_lt.mp fun hpos ↦
    hnot ((attentionTSPRolloutProb_pos_iff_bijective W act initP loc π).mp hpos))
    (attentionTSPRolloutProb_nonneg W act initP loc π)

/-- **Hamiltonian Tour Normalization**: total Attention-TSP probability mass over valid
permutations `Equiv.Perm (Fin n)` equals `1`. -/
theorem sum_perm_attentionTSPRolloutProb_eq_one
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∑ π : Equiv.Perm (Fin n), attentionTSPRolloutProb W act initP loc (⇑π) = 1 := by
  have hall : ∑ π : (Fin n → Fin n), attentionTSPRolloutProb W act initP loc π = 1 := by
    have hfn : (fun π : Fin n → Fin n ↦ attentionTSPRolloutProb W act initP loc π) =
        rolloutProb (attentionTSPStepProb W act initP loc) := by
      funext π; exact attentionTSPRolloutProb_def W act initP loc π
    rw [hfn]
    exact sum_rolloutProb_eq_one (sum_attentionTSPStepProb_eq_one W act initP loc)
  rw [← hall]
  have hbij :
      (∑ π : Equiv.Perm (Fin n), attentionTSPRolloutProb W act initP loc (⇑π)) =
        ∑ π ∈ Finset.univ.filter (fun π : Fin n → Fin n ↦ Function.Bijective π),
          attentionTSPRolloutProb W act initP loc π := by
    classical
    symm
    refine Finset.sum_bij
      (s := Finset.univ.filter (fun π : Fin n → Fin n ↦ Function.Bijective π))
      (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun π hπ ↦ Equiv.ofBijective π (Finset.mem_filter.mp hπ).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg (fun e : Equiv.Perm (Fin n) ↦ (⇑e : Fin n → Fin n)) h)
      (fun π _ ↦ ⟨⇑π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩,
        DFunLike.ext' rfl⟩)
      fun _ _ ↦ rfl
  rw [hbij]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Fin n → Fin n ↦
    Function.Bijective π)]
  have hzero :
      (∑ π ∈ Finset.univ.filter (fun π : Fin n → Fin n ↦ ¬ Function.Bijective π),
        attentionTSPRolloutProb W act initP loc π) = 0 :=
    Finset.sum_eq_zero fun π hπ ↦
      attentionTSPRolloutProb_eq_zero_of_not_bijective W act initP loc
        (Finset.mem_filter.mp hπ).2
  rw [hzero, add_zero]

/-- $S_n$-permutation equivariance of `attentionTSPStepProb` under city relabeling `loc ∘ σ`. -/
@[simp, grind =] theorem attentionTSPStepProb_comp_perm
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin n))
    (t : Fin n) (pref : Fin t.val → Fin n) (a : Fin n) :
    attentionTSPStepProb W act initP (loc ∘ σ) t pref a =
      attentionTSPStepProb W act initP loc t (fun k ↦ σ (pref k)) (σ a) := by
  rw [attentionTSPStepProb_eq_actorDist, attentionTSPStepProb_eq_actorDist,
    tspNodeCoordEmbed_comp]
  set x := tspNodeCoordEmbed loc
  set h := backboneEncode W act x
  have hctx :
      attentionTSPContext (backboneEncode W act (x ∘ σ)) (attentionTSPRolloutState pref) initP =
        attentionTSPContext h (attentionTSPRolloutState (fun k ↦ σ (pref k))) initP := by
    rw [backboneEncode_comp_perm]
    have hpref : pref = (fun k ↦ σ.symm (σ (pref k))) := by ext k; simp
    conv_lhs => rw [hpref]
    exact attentionTSPContext_comp_perm h initP (fun k ↦ σ (pref k)) σ
  have hmask :
      tspMask (attentionTSPRolloutState pref) =
        tspMask (attentionTSPRolloutState (fun k ↦ σ (pref k))) ∘ σ := by
    rw [tspMask_attentionTSPRolloutState_comp_perm]
    simp
  rw [hctx, hmask]
  exact actorDist_comp_perm W act x
    (attentionTSPContext h (attentionTSPRolloutState (fun k ↦ σ (pref k))) initP)
    (tspMask (attentionTSPRolloutState (fun k ↦ σ (pref k)))) σ a

/-- $S_n$-permutation equivariance of `attentionTSPRolloutProb`: relabeling cities by `σ`
permutes tour probabilities by `π ↦ π.trans σ`. -/
@[simp, grind =] theorem attentionTSPRolloutProb_comp_perm
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (σ π : Equiv.Perm (Fin n)) :
    attentionTSPRolloutProb W act initP (loc ∘ σ) (⇑π) =
      attentionTSPRolloutProb W act initP loc (⇑(π.trans σ)) := by
  rw [attentionTSPRolloutProb_def, attentionTSPRolloutProb_def,
    rolloutProb_apply, rolloutProb_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [attentionTSPStepProb_comp_perm]
  rfl

/-- Expected Euclidean TSP tour length induced by the refactored Attention Model policy over
valid Hamiltonian tours `Equiv.Perm (Fin n)`. -/
noncomputable def attentionTSPExpectedLength
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  expectedReturn
    (fun (loc' : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin n)) ↦
      attentionTSPRolloutProb W act initP loc' (⇑π))
    (tspTourLength loc) loc

lemma attentionTSPExpectedLength_def
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) :
    attentionTSPExpectedLength W act initP loc =
      ∑ π : Equiv.Perm (Fin n),
        attentionTSPRolloutProb W act initP loc (⇑π) * tspTourLength loc π := by
  rw [attentionTSPExpectedLength, expectedReturn_apply]

/-- **End-to-End $S_n$-Permutation Invariance of Attention-TSP Expected Tour Length (`Section 1`,
line 66)**: for every city relabeling `σ : Equiv.Perm (Fin n)`, the expected Euclidean tour length
of the refactored Attention Model is strictly invariant under `loc ∘ σ`. -/
theorem attentionTSPExpectedLength_comp_perm
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin n)) :
    attentionTSPExpectedLength W act initP (loc ∘ σ) =
      attentionTSPExpectedLength W act initP loc := by
  rw [attentionTSPExpectedLength_def, attentionTSPExpectedLength_def]
  simp_rw [attentionTSPRolloutProb_comp_perm, tspTourLength_comp]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun π ↦ π.trans σ
      invFun := fun π ↦ π.trans σ.symm
      left_inv := fun π ↦ by ext i; simp
      right_inv := fun π ↦ by ext i; simp }
  exact Equiv.sum_comp e
    (fun π : Equiv.Perm (Fin n) ↦
      attentionTSPRolloutProb W act initP loc (⇑π) * tspTourLength loc π)

/-- Sandwich lower bound: `tspOptLength loc ≤ attentionTSPExpectedLength W act initP loc`. -/
theorem tspOptLength_le_attentionTSPExpectedLength
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ} [NeZero n]
    (W : RefactoredAttentionWeights numHeads 2 dModel (3 * dModel) dKey dVal dHidden dCritic)
    (act : ℝ → ℝ) (initP : Fin (2 * dModel) → ℝ)
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) :
    tspOptLength loc ≤ attentionTSPExpectedLength W act initP loc := by
  rw [attentionTSPExpectedLength_def]
  calc
    tspOptLength loc
        = (∑ π : Equiv.Perm (Fin n), attentionTSPRolloutProb W act initP loc (⇑π)) *
            tspOptLength loc := by
          rw [sum_perm_attentionTSPRolloutProb_eq_one, one_mul]
    _ = ∑ π : Equiv.Perm (Fin n),
          attentionTSPRolloutProb W act initP loc (⇑π) * tspOptLength loc := Finset.sum_mul _ _ _
    _ ≤ ∑ π : Equiv.Perm (Fin n),
          attentionTSPRolloutProb W act initP loc (⇑π) * tspTourLength loc π := by
          refine Finset.sum_le_sum fun π _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (tspOptLength_le loc π)
            (attentionTSPRolloutProb_nonneg W act initP loc (⇑π))

end AttentionTSPPipeline

section AttentionCVRPPipeline

/-- Static 2D coordinate embedding for all `n + 1` CVRP nodes (`0` = depot, `i.succ` = customer
`i`) extracted from `cvrpNodeCoord inst`. -/
def cvrpNodeStaticEmbed {n : ℕ} (inst : CVRPInstance n) : Fin (n + 1) → Fin 2 → ℝ :=
  fun v c ↦ (cvrpNodeCoord inst v).ofLp c

lemma cvrpNodeStaticEmbed_def {n : ℕ} (inst : CVRPInstance n) :
    cvrpNodeStaticEmbed inst = fun v c ↦ (cvrpNodeCoord inst v).ofLp c := rfl

/-- Dynamic 1D node features for CVRP (`Section 3`, line 102; `Appendix B.2`, line 750):
remaining customer demands `st.remDemand i` at customer nodes `i.succ` and `0` at depot `0`. -/
def cvrpDynamicNodeFeat {n : ℕ} (st : CVRPState n) : Fin (n + 1) → Fin 1 → ℝ :=
  fun v _ ↦ Fin.cases 0 st.remDemand v

lemma cvrpDynamicNodeFeat_def {n : ℕ} (st : CVRPState n) :
    cvrpDynamicNodeFeat st = fun v _ ↦ Fin.cases 0 st.remDemand v := rfl

@[simp, grind =] lemma cvrpDynamicNodeFeat_zero {n : ℕ} (st : CVRPState n) :
    cvrpDynamicNodeFeat st 0 0 = 0 := rfl

@[simp, grind =] lemma cvrpDynamicNodeFeat_succ {n : ℕ} (st : CVRPState n) (i : Fin n) :
    cvrpDynamicNodeFeat st i.succ 0 = st.remDemand i := rfl

/-- CVRP decoder global context `[graphMeanEmbed h, h st.currentNode, st.currentLoad]`
combining graph embedding, current node embedding, and remaining vehicle load
(`Section 3`, line 102; `Appendix B.2`, lines 725–732). -/
noncomputable def attentionCVRPContext {n dModel : ℕ} (h : Fin (n + 1) → Fin dModel → ℝ)
    (st : CVRPState n) : Fin (2 * dModel + 1) → ℝ :=
  Fin.append (finPairAppend (graphMeanEmbed h) (h st.currentNode)) (fun _ ↦ st.currentLoad)

lemma attentionCVRPContext_def {n dModel : ℕ} (h : Fin (n + 1) → Fin dModel → ℝ)
    (st : CVRPState n) :
    attentionCVRPContext h st =
      Fin.append (finPairAppend (graphMeanEmbed h) (h st.currentNode))
        (fun _ ↦ st.currentLoad) := rfl

/-- Dynamic Attention-CVRP decoder action probabilities combining cached static `backboneEncode`
embeddings with step-varying `addDynamicDecoderKV` projections of `cvrpDynamicNodeFeat st` and
global context `attentionCVRPContext h st`. -/
noncomputable def attentionCVRPStepDist
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads 2 dModel (2 * dModel + 1) dKey dVal dHidden dCritic)
    (dynW : DynamicNodeProjWeights numHeads 1 dModel dKey dVal) (act : ℝ → ℝ)
    (inst : CVRPInstance n) (st : CVRPState n) : Fin (n + 1) → ℝ :=
  let h := backboneEncode W act (cvrpNodeStaticEmbed inst)
  let kv := addDynamicDecoderKV dynW (precomputeDecoderKV W.decoder h) (cvrpDynamicNodeFeat st)
  decoderProbsFromKV W.decoder W.clipBound kv (attentionCVRPContext h st) (cvrpMask st)

lemma attentionCVRPStepDist_def
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads 2 dModel (2 * dModel + 1) dKey dVal dHidden dCritic)
    (dynW : DynamicNodeProjWeights numHeads 1 dModel dKey dVal) (act : ℝ → ℝ)
    (inst : CVRPInstance n) (st : CVRPState n) :
    attentionCVRPStepDist W dynW act inst st =
      let h := backboneEncode W act (cvrpNodeStaticEmbed inst)
      let kv :=
        addDynamicDecoderKV dynW (precomputeDecoderKV W.decoder h) (cvrpDynamicNodeFeat st)
      decoderProbsFromKV W.decoder W.clipBound kv (attentionCVRPContext h st) (cvrpMask st) := rfl

/-- Feasible-action `PMF (Fin (n + 1))` induced by the dynamic Attention-CVRP decoder at every
reachable feasible state `inst.IsFeasibleState st` on an admissible instance `inst.IsAdmissible`. -/
noncomputable def attentionCVRPStepPMF
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads 2 dModel (2 * dModel + 1) dKey dVal dHidden dCritic)
    (dynW : DynamicNodeProjWeights numHeads 1 dModel dKey dVal) (act : ℝ → ℝ)
    {inst : CVRPInstance n} (hAdm : inst.IsAdmissible) {st : CVRPState n}
    (hFeas : inst.IsFeasibleState st) : PMF (Fin (n + 1)) :=
  let h := backboneEncode W act (cvrpNodeStaticEmbed inst)
  let kv := addDynamicDecoderKV dynW (precomputeDecoderKV W.decoder h) (cvrpDynamicNodeFeat st)
  let qGl := decoderGlimpseFromKV W.decoder kv (attentionCVRPContext h st) (cvrpMask st)
  maskedSoftmaxPMF (cvrpMask st)
    (fun l ↦ clippedDotScore W.clipBound qGl (kv.logitKeys l))
    (exists_unmasked_cvrpAction hAdm hFeas)

@[simp, grind =] theorem toReal_attentionCVRPStepPMF_apply
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads 2 dModel (2 * dModel + 1) dKey dVal dHidden dCritic)
    (dynW : DynamicNodeProjWeights numHeads 1 dModel dKey dVal) (act : ℝ → ℝ)
    {inst : CVRPInstance n} (hAdm : inst.IsAdmissible) {st : CVRPState n}
    (hFeas : inst.IsFeasibleState st) (a : Fin (n + 1)) :
    (attentionCVRPStepPMF W dynW act hAdm hFeas a).toReal =
      attentionCVRPStepDist W dynW act inst st a := by
  rw [attentionCVRPStepPMF, attentionCVRPStepDist_def]
  dsimp only
  rw [decoderProbsFromKV_def]
  exact toReal_maskedSoftmaxPMF_apply _ _ _ a

/-- The `PMF` support of `attentionCVRPStepPMF` consists strictly of unmasked capacity-feasible
actions `cvrpMask st a = false`. -/
theorem mem_support_attentionCVRPStepPMF_iff
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads 2 dModel (2 * dModel + 1) dKey dVal dHidden dCritic)
    (dynW : DynamicNodeProjWeights numHeads 1 dModel dKey dVal) (act : ℝ → ℝ)
    {inst : CVRPInstance n} (hAdm : inst.IsAdmissible) {st : CVRPState n}
    (hFeas : inst.IsFeasibleState st) (a : Fin (n + 1)) :
    a ∈ (attentionCVRPStepPMF W dynW act hAdm hFeas).support ↔ cvrpMask st a = false := by
  rw [attentionCVRPStepPMF]
  exact mem_support_maskedSoftmaxPMF_iff _ _ _ a

/-- **End-to-End CVRP Support-Rollout Termination (`Sections 3 & 5.2`)**: any trajectory `u` whose
first `2 * n` actions lie in the support of `attentionCVRPStepPMF` preserves `inst.IsFeasibleState`
at every step and terminates with `cvrpAllFinished = true` in at most `2 * n` steps. -/
theorem attentionCVRP_support_rollout_terminates
    {n numHeads dModel dKey dVal dHidden dCritic : ℕ}
    (W : RefactoredAttentionWeights numHeads 2 dModel (2 * dModel + 1) dKey dVal dHidden dCritic)
    (dynW : DynamicNodeProjWeights numHeads 1 dModel dKey dVal) (act : ℝ → ℝ)
    {inst : CVRPInstance n} (hAdm : inst.IsAdmissible) (u : ℕ → Fin (n + 1))
    (hu : ∀ t : ℕ, (hFeas : inst.IsFeasibleState (cvrpRolloutState inst u t)) →
      cvrpAllFinished (cvrpRolloutState inst u t) = false →
        u t ∈ (attentionCVRPStepPMF W dynW act hAdm hFeas).support) :
    (∀ t : ℕ, inst.IsFeasibleState (cvrpRolloutState inst u t)) ∧
      (∀ t < 2 * n, cvrpAllFinished (cvrpRolloutState inst u t) = false →
        cvrpMask (cvrpRolloutState inst u t) (u t) = false) ∧
      ∀ k ≥ 2 * n, cvrpAllFinished (cvrpRolloutState inst u k) = true := by
  have hinv : ∀ t : ℕ, inst.IsFeasibleState (cvrpRolloutState inst u t) := by
    intro t
    induction t with
    | zero => rw [cvrpRolloutState_zero]; exact isFeasibleState_cvrpInitState hAdm
    | succ t ih =>
      rw [cvrpRolloutState_succ]
      cases hfin : cvrpAllFinished (cvrpRolloutState inst u t)
      · have hsup := hu t ih hfin
        have hmask := (mem_support_attentionCVRPStepPMF_iff W dynW act hAdm ih (u t)).mp hsup
        exact isFeasibleState_cvrpNextState hAdm ih hmask
      · have hmask0 : cvrpMask (cvrpRolloutState inst u t) (u t) = false ∨ u t ≠ 0 := by
          by_cases hu0 : u t = 0
          · left; simp [hu0, hfin]
          · right; exact hu0
        rcases hmask0 with hm | hne
        · exact isFeasibleState_cvrpNextState hAdm ih hm
        · obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hne
          rw [hi, cvrpNextState_succ]
          have hall := (cvrpAllFinished_eq_true_iff _).mp hfin
          have hrem_i : (cvrpRolloutState inst u t).remDemand i = 0 :=
            le_antisymm (hall i) (ih.2.1 i).1
          rw [hrem_i, sub_zero]
          refine ⟨ih.1, fun j ↦ ?_, fun h0 ↦ absurd h0 (Fin.succ_ne_zero i)⟩
          by_cases hji : j = i
          · subst hji; simp [(hAdm.2 j).1.le]
          · simpa [Function.update_of_ne hji] using ih.2.1 j
  have hfeas_unmask : ∀ t < 2 * n, cvrpAllFinished (cvrpRolloutState inst u t) = false →
      cvrpMask (cvrpRolloutState inst u t) (u t) = false := fun t _ hfin ↦
    (mem_support_attentionCVRPStepPMF_iff W dynW act hAdm (hinv t) (u t)).mp (hu t (hinv t) hfin)
  exact ⟨hinv, hfeas_unmask, fun k hk ↦ cvrpAllFinished_cvrpRolloutState inst hfeas_unmask hk⟩

end AttentionCVRPPipeline

/-! ### 4. Section 8 Speedups, Optimality-Gap Relations, and Joint Non-Vacuity -/

section SpeedupsAndGaps

/-- Training-time speedup ratio `tBase / tNew` (`Section 1` line 77; `Section 8` Tables 3–4). -/
noncomputable def rlorSpeedupRatio (tBase tNew : ℝ) : ℝ := tBase / tNew

theorem rlorSpeedupRatio_def (tBase tNew : ℝ) : rlorSpeedupRatio tBase tNew = tBase / tNew := rfl

/-- When `0 < tNew` and `k * tNew < tBase`, the speedup ratio strictly exceeds `k`. -/
theorem rlorSpeedupRatio_gt {tBase tNew k : ℝ} (htNew : 0 < tNew) (hlt : k * tNew < tBase) :
    k < rlorSpeedupRatio tBase tNew :=
  (lt_div_iff₀ htNew).mpr hlt

/-- Headline RLOR training-time speedups (`Section 1` line 77 & `Table 4`: `25h -> 3h` gives
`25 / 3 > 8`; `Table 3` time to `6.0` on TSP50: `50m -> 14m` gives `50 / 14 > 3`). -/
theorem rlorSpeedupRatio_headlines :
    (8 : ℝ) < rlorSpeedupRatio 25 3 ∧ (3 : ℝ) < rlorSpeedupRatio 50 14 := by
  refine ⟨rlorSpeedupRatio_gt (by norm_num) (by norm_num),
    rlorSpeedupRatio_gt (by norm_num) (by norm_num)⟩

/-- Section 8 (`Table 1` & `Table 4`) TSP50 and CVRP50 optimality-gap orderings computed via
`Optimization.optimalityGap`: `TSP50` (`5.71 < 5.79 < 5.80 < 5.83` vs `5.69`) and `CVRP50`
(`10.82 < 10.91 < 10.98` vs `10.38`), plus nonnegativity and exact gap bounds. -/
theorem rlorSection8_optimalityGaps :
    0 < Optimization.optimalityGap (5.71 : ℝ) 5.69 ∧
      Optimization.optimalityGap (5.71 : ℝ) 5.69 <
        Optimization.optimalityGap (5.79 : ℝ) 5.69 ∧
      Optimization.optimalityGap (5.79 : ℝ) 5.69 <
        Optimization.optimalityGap (5.80 : ℝ) 5.69 ∧
      Optimization.optimalityGap (5.80 : ℝ) 5.69 <
        Optimization.optimalityGap (5.83 : ℝ) 5.69 ∧
      0 < Optimization.optimalityGap (10.82 : ℝ) 10.38 ∧
      Optimization.optimalityGap (10.82 : ℝ) 10.38 <
        Optimization.optimalityGap (10.91 : ℝ) 10.38 ∧
      Optimization.optimalityGap (10.91 : ℝ) 10.38 <
        Optimization.optimalityGap (10.98 : ℝ) 10.38 := by
  simp only [Optimization.optimalityGap_def]
  norm_num

end SpeedupsAndGaps

section JointNonVacuityWitness

/-- Concrete 3-city planar Euclidean TSP instance `(0, 0), (1, 0), (0, 2)` in
`EuclideanSpace ℝ (Fin 2)` for the Equation (3) gradient witness. -/
noncomputable def rlorWitnessTSP3 : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![0, 2]

/-- Concrete 2-head, `dModel = 2`, `dCtx = 6` (`3 * dModel`) refactored Attention weights for the
end-to-end TSP4 pipeline (`clipBound = 10`, nonzero projections and Critic). -/
def rlorTSP4Weights : RefactoredAttentionWeights 2 2 2 6 2 2 2 2 where
  staticEmbed := exampleRefactoredWeights.staticEmbed
  encoderLayers := exampleRefactoredWeights.encoderLayers
  decoder :=
    { wQ := fun _ ↦ Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
      wK := exampleRefactoredWeights.decoder.wK
      wV := exampleRefactoredWeights.decoder.wV
      wO := exampleRefactoredWeights.decoder.wO
      wKLogit := exampleRefactoredWeights.decoder.wKLogit }
  clipBound := 10
  critic1 := exampleRefactoredWeights.critic1
  critic2 := exampleRefactoredWeights.critic2

/-- Concrete 2-head, `dModel = 2`, `dCtx = 5` (`2 * dModel + 1`) refactored Attention weights for
the end-to-end CVRP3 pipeline (`clipBound = 10`). -/
def rlorCVRP3Weights : RefactoredAttentionWeights 2 2 2 5 2 2 2 2 where
  staticEmbed := exampleRefactoredWeights.staticEmbed
  encoderLayers := exampleRefactoredWeights.encoderLayers
  decoder :=
    { wQ := fun _ ↦ Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
      wK := exampleRefactoredWeights.decoder.wK
      wV := exampleRefactoredWeights.decoder.wV
      wO := exampleRefactoredWeights.decoder.wO
      wKLogit := exampleRefactoredWeights.decoder.wKLogit }
  clipBound := 10
  critic1 := exampleRefactoredWeights.critic1
  critic2 := exampleRefactoredWeights.critic2

/-- Parameterized 3-step (`T + 1 = 3`, `T = 2 ≥ 1`) causal step policy over `Fin 3`:
places logit `θ` on city `1` at step `0`, logit `θ` on city `0` at step `1`, and logit `0`
everywhere else. -/
noncomputable def rlorTSP3StepProb (θ : ℝ) : (t : Fin 3) → (Fin t.val → Fin 3) → Fin 3 → ℝ
  | ⟨0, _⟩, _, a => if a = 1 then Real.exp θ / (Real.exp θ + 2) else 1 / (Real.exp θ + 2)
  | ⟨1, _⟩, _, a => if a = 0 then Real.exp θ / (Real.exp θ + 2) else 1 / (Real.exp θ + 2)
  | ⟨2, _⟩, _, _ => 1 / 3

/-- Causal step-wise return on `rlorWitnessTSP3`: step `0` yields `0`, step `1` yields
`-dist (rlorWitnessTSP3 (inc 0)) (rlorWitnessTSP3 (inc 1))`, and step `2` yields
`-(dist (rlorWitnessTSP3 (inc 1)) (rlorWitnessTSP3 (inc 2)) +
   dist (rlorWitnessTSP3 (inc 2)) (rlorWitnessTSP3 (inc 0)))`, matching the incremental TSP
step rewards on `(0, 1, 2)`. -/
noncomputable def rlorTSP3StepReward : (t : Fin 3) → (Fin (t.val + 1) → Fin 3) → ℝ
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, inc => -dist (rlorWitnessTSP3 (inc 0)) (rlorWitnessTSP3 (inc 1))
  | ⟨2, _⟩, inc =>
    -(dist (rlorWitnessTSP3 (inc 1)) (rlorWitnessTSP3 (inc 2)) +
      dist (rlorWitnessTSP3 (inc 2)) (rlorWitnessTSP3 (inc 0)))

private lemma rlorTSP3StepProb_pos (θ : ℝ) (t : Fin 3) (h : Fin t.val → Fin 3) (a : Fin 3) :
    0 < rlorTSP3StepProb θ t h a := by
  fin_cases t <;> dsimp only [rlorTSP3StepProb]
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · positivity

private lemma sum_rlorTSP3StepProb_eq_one (θ : ℝ) (t : Fin 3) (h : Fin t.val → Fin 3) :
    ∑ a : Fin 3, rlorTSP3StepProb θ t h a = 1 := by
  have hden : Real.exp θ + 2 ≠ 0 := by positivity
  fin_cases t <;> rw [Fin.sum_univ_three] <;>
    simp only [rlorTSP3StepProb, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq, zero_ne_one]
  · field_simp [hden]; ring
  · field_simp [hden]; ring
  · norm_num

private lemma rlorWitnessTSP3_dists :
    dist (rlorWitnessTSP3 0) (rlorWitnessTSP3 1) = 1 ∧
      dist (rlorWitnessTSP3 1) (rlorWitnessTSP3 0) = 1 ∧
      dist (rlorWitnessTSP3 0) (rlorWitnessTSP3 2) = 2 ∧
      dist (rlorWitnessTSP3 2) (rlorWitnessTSP3 0) = 2 ∧
      dist (rlorWitnessTSP3 1) (rlorWitnessTSP3 2) = Real.sqrt 5 ∧
      dist (rlorWitnessTSP3 2) (rlorWitnessTSP3 1) = Real.sqrt 5 := by
  have d01 : dist (rlorWitnessTSP3 0) (rlorWitnessTSP3 1) = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    simp [rlorWitnessTSP3, Real.dist_eq]
  have d02 : dist (rlorWitnessTSP3 0) (rlorWitnessTSP3 2) = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    simp [rlorWitnessTSP3, Real.dist_eq]
  have d12 : dist (rlorWitnessTSP3 1) (rlorWitnessTSP3 2) = Real.sqrt 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 5), Real.sq_sqrt (by norm_num),
      PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    simp [rlorWitnessTSP3, Real.dist_eq]; norm_num
  exact ⟨d01, (dist_comm _ _).trans d01, d02, (dist_comm _ _).trans d02,
    d12, (dist_comm _ _).trans d12⟩

private lemma totalTrajectoryReturn_rlorTSP3 (π : Fin 3 → Fin 3) :
    totalTrajectoryReturn rlorTSP3StepReward π =
      -(dist (rlorWitnessTSP3 (π 0)) (rlorWitnessTSP3 (π 1)) +
        dist (rlorWitnessTSP3 (π 1)) (rlorWitnessTSP3 (π 2)) +
        dist (rlorWitnessTSP3 (π 2)) (rlorWitnessTSP3 (π 0))) := by
  rw [totalTrajectoryReturn_apply, Fin.sum_univ_three]
  dsimp [rlorTSP3StepReward]
  ring

private lemma sum_fin3_pair_dist (a : Fin 3) :
    (∑ c : Fin 3, dist (rlorWitnessTSP3 a) (rlorWitnessTSP3 c)) =
      if a = 0 then 3 else if a = 1 then 1 + Real.sqrt 5 else 2 + Real.sqrt 5 := by
  obtain ⟨d01, d10, d02, d20, d12, d21⟩ := rlorWitnessTSP3_dists
  rw [Fin.sum_univ_three]
  fin_cases a <;> simp [dist_self, d01, d10, d02, d20, d12, d21]
  ring

private lemma expectedReturn_rlorTSP3_formula (θ : ℝ) :
    expectedReturn (fun θ' ↦ rolloutProb (rlorTSP3StepProb θ'))
        (totalTrajectoryReturn rlorTSP3StepReward) θ =
      -(((1 : ℝ) / 3) * ((Real.exp θ / (Real.exp θ + 2)) * (Real.exp θ / (Real.exp θ + 2))) *
          (7 + Real.sqrt 5) +
        ((1 : ℝ) / 3) * ((Real.exp θ / (Real.exp θ + 2)) * (1 / (Real.exp θ + 2))) *
          (22 + 8 * Real.sqrt 5) +
        ((1 : ℝ) / 3) * ((1 / (Real.exp θ + 2)) * (1 / (Real.exp θ + 2))) *
          (25 + 9 * Real.sqrt 5)) := by
  rw [expectedReturn_apply]
  have hrew :
      (∑ π : Fin 3 → Fin 3,
        rolloutProb (rlorTSP3StepProb θ) π * totalTrajectoryReturn rlorTSP3StepReward π) =
      -(∑ π : Fin 3 → Fin 3,
        rolloutProb (rlorTSP3StepProb θ) π *
          (dist (rlorWitnessTSP3 (π 0)) (rlorWitnessTSP3 (π 1)) +
           dist (rlorWitnessTSP3 (π 1)) (rlorWitnessTSP3 (π 2)) +
           dist (rlorWitnessTSP3 (π 2)) (rlorWitnessTSP3 (π 0)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [totalTrajectoryReturn_rlorTSP3, mul_neg]
  rw [hrew]; congr 1
  let e3 : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun π ↦ (π 0, π 1, π 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun π ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e3 _ (fun t ↦
      (rlorTSP3StepProb θ 0 (fun _ ↦ 0) t.1 *
       rlorTSP3StepProb θ 1 (fun _ ↦ t.1) t.2.1 * (1 / 3)) *
      (dist (rlorWitnessTSP3 t.1) (rlorWitnessTSP3 t.2.1) +
       dist (rlorWitnessTSP3 t.2.1) (rlorWitnessTSP3 t.2.2) +
       dist (rlorWitnessTSP3 t.2.2) (rlorWitnessTSP3 t.1))) ?_]
  · simp_rw [Fintype.sum_prod_type]
    have h12 : ∀ a b : Fin 3,
        (∑ c : Fin 3,
          (rlorTSP3StepProb θ 0 (fun _ ↦ 0) a *
           rlorTSP3StepProb θ 1 (fun _ ↦ a) b * (1 / 3)) *
          (dist (rlorWitnessTSP3 a) (rlorWitnessTSP3 b) +
           dist (rlorWitnessTSP3 b) (rlorWitnessTSP3 c) +
           dist (rlorWitnessTSP3 c) (rlorWitnessTSP3 a))) =
        (rlorTSP3StepProb θ 0 (fun _ ↦ 0) a * rlorTSP3StepProb θ 1 (fun _ ↦ a) b * (1 / 3)) *
          (3 * dist (rlorWitnessTSP3 a) (rlorWitnessTSP3 b) +
           (∑ c : Fin 3, dist (rlorWitnessTSP3 b) (rlorWitnessTSP3 c)) +
           (∑ c : Fin 3, dist (rlorWitnessTSP3 a) (rlorWitnessTSP3 c))) := by
      intro a b
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, dist_comm _ (rlorWitnessTSP3 a)]
      ring
    simp_rw [h12, sum_fin3_pair_dist, Fin.sum_univ_three]
    obtain ⟨d01, d10, d02, d20, d12, d21⟩ := rlorWitnessTSP3_dists
    simp only [rlorTSP3StepProb, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero, Fin.reduceEq,
      dist_self, d01, d10, d02, d20, d12, d21]
    ring
  · intro π
    rw [rolloutProb_apply, Fin.prod_univ_three]
    simp only [rlorTSP3StepProb]
    rfl

private lemma rlorTSP3_expectedReturn_hasDerivAt_zero :
    HasDerivAt
      (expectedReturn (fun θ' ↦ rolloutProb (rlorTSP3StepProb θ'))
        (totalTrajectoryReturn rlorTSP3StepReward))
      ((2 * Real.sqrt 5) / 27) 0 := by
  have hexp0 : HasDerivAt Real.exp 1 0 := by simpa [Real.exp_zero] using Real.hasDerivAt_exp 0
  have hden0 : HasDerivAt (fun θ ↦ Real.exp θ + 2) 1 0 := hexp0.add_const 2
  have hne3 : Real.exp (0 : ℝ) + 2 ≠ 0 := by norm_num [Real.exp_zero]
  have hp : HasDerivAt (fun θ ↦ Real.exp θ / (Real.exp θ + 2)) (2 / 9) 0 :=
    (hexp0.div hden0 hne3).congr_deriv (by norm_num [Real.exp_zero])
  have hq : HasDerivAt (fun θ ↦ 1 / (Real.exp θ + 2)) (-1 / 9) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden0 hne3).congr_deriv (by norm_num [Real.exp_zero])
  have hpp : HasDerivAt (fun θ ↦ (Real.exp θ / (Real.exp θ + 2)) *
      (Real.exp θ / (Real.exp θ + 2))) (4 / 27) 0 := by
    have h := hp.mul hp
    simp only [Real.exp_zero] at h
    exact h.congr_deriv (by norm_num)
  have hpq : HasDerivAt (fun θ ↦ (Real.exp θ / (Real.exp θ + 2)) *
      (1 / (Real.exp θ + 2))) (1 / 27) 0 := by
    have h := hp.mul hq
    simp only [Real.exp_zero] at h
    exact h.congr_deriv (by norm_num)
  have hqq : HasDerivAt (fun θ ↦ (1 / (Real.exp θ + 2)) *
      (1 / (Real.exp θ + 2))) (-2 / 27) 0 := by
    have h := hq.mul hq
    simp only [Real.exp_zero] at h
    exact h.congr_deriv (by norm_num)
  have hcomb : HasDerivAt (fun θ ↦
      -(((1 : ℝ) / 3) * ((Real.exp θ / (Real.exp θ + 2)) * (Real.exp θ / (Real.exp θ + 2))) *
          (7 + Real.sqrt 5) +
        ((1 : ℝ) / 3) * ((Real.exp θ / (Real.exp θ + 2)) * (1 / (Real.exp θ + 2))) *
          (22 + 8 * Real.sqrt 5) +
        ((1 : ℝ) / 3) * ((1 / (Real.exp θ + 2)) * (1 / (Real.exp θ + 2))) *
          (25 + 9 * Real.sqrt 5)))
      ((2 * Real.sqrt 5) / 27) 0 := by
    have h1 := ((hpp.const_mul ((1 : ℝ) / 3)).mul_const (7 + Real.sqrt 5))
    have h2 := ((hpq.const_mul ((1 : ℝ) / 3)).mul_const (22 + 8 * Real.sqrt 5))
    have h3 := ((hqq.const_mul ((1 : ℝ) / 3)).mul_const (25 + 9 * Real.sqrt 5))
    exact (((h1.add h2).add h3).neg).congr_deriv (by ring)
  exact hcomb.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ ↦ expectedReturn_rlorTSP3_formula θ)

private lemma rlorTSP3_grad_pos : (0 : ℝ) < (2 * Real.sqrt 5) / 27 := by positivity

/-- **Joint Intended-Domain Non-Vacuity & Euclidean-TSP Equation (3) Discrepancy Theorem**:
simultaneously verifies on genuine instantiated RLOR objects (`benchmarkTSP4`, `benchmarkCVRP3`,
`rlorTSP4Weights`, `rlorCVRP3Weights`, `exampleDynamicProjWeights`, `rlorAdamParams`,
`ppoClippedTerm`, and `rlorWitnessTSP3`) that:
1. `benchmarkTSP4` has positive optimal length `14` and non-constant tours (`14 < 16`), and
   `rlorTSP4Weights` induces a normalized distribution over `Equiv.Perm (Fin 4)` assigning strictly
   positive probability to valid Hamiltonian tours and `0` to non-Hamiltonian sequences,
2. `benchmarkCVRP3.IsAdmissible` holds and `attentionCVRPStepPMF rlorCVRP3Weights
   exampleDynamicProjWeights` defines a valid capacity-feasible `PMF` at every reachable state
   along `benchmarkCVRP3Policy`,
3. `rlorAdamParams.IsAdmissible` holds and `ppoClippedTerm (1 / 5) r A ≤ r * A`,
4. On the 3-city Euclidean TSP instance `rlorWitnessTSP3` (`T = 2 ≥ 1`, horizon `3` steps), the
   exact policy gradient `∇_θ J(θ | rlorWitnessTSP3)` at `θ = 0` equals `stepwiseScoreSum` and is
   strictly nonzero, so Equation (3)'s uniform-step expectation `stepwiseUniformExpectation`
   strictly differs from `∇_θ J(0 | rlorWitnessTSP3)` for every causal state baseline `b`. -/
theorem rlor_intended_domain_joint_nonvacuity
    (b : (t : Fin 3) → (Fin t.val → Fin 3) → ℝ) (r A : ℝ) :
    (0 < tspOptLength benchmarkTSP4 ∧
      tspOptLength benchmarkTSP4 < tspTourLength benchmarkTSP4 (Equiv.swap 2 3) ∧
      (∑ π : Equiv.Perm (Fin 4),
        attentionTSPRolloutProb rlorTSP4Weights Real.tanh 0 benchmarkTSP4 (⇑π)) = 1 ∧
      0 < attentionTSPRolloutProb rlorTSP4Weights Real.tanh 0 benchmarkTSP4
        (⇑(1 : Equiv.Perm (Fin 4))) ∧
      attentionTSPRolloutProb rlorTSP4Weights Real.tanh 0 benchmarkTSP4 (fun _ ↦ 0) = 0) ∧
    (benchmarkCVRP3.IsAdmissible ∧
      (∃ u : ℕ → Fin 4, u = benchmarkCVRP3Policy ∧
        (∀ t : ℕ, benchmarkCVRP3.IsFeasibleState (cvrpRolloutState benchmarkCVRP3 u t)) ∧
        (∀ t : ℕ, (hFeas : benchmarkCVRP3.IsFeasibleState (cvrpRolloutState benchmarkCVRP3 u t)) →
          t < 5 →
          u t ∈ (attentionCVRPStepPMF rlorCVRP3Weights exampleDynamicProjWeights Real.tanh
            isAdmissible_benchmarkCVRP3 hFeas).support) ∧
        cvrpAllFinished (cvrpRolloutState benchmarkCVRP3 u 4) = true)) ∧
    (rlorAdamParams.IsAdmissible ∧ ppoClippedTerm (1 / 5) r A ≤ r * A) ∧
    (∃ dpStep : (t : Fin 3) → (Fin t.val → Fin 3) → Fin 3 → (ℝ →L[ℝ] ℝ),
      let dLog : (t : Fin 3) → (Fin t.val → Fin 3) → Fin 3 → (ℝ →L[ℝ] ℝ) :=
        fun t h a ↦ (rlorTSP3StepProb 0 t h a)⁻¹ • dpStep t h a
      HasFDerivAt
        (expectedReturn (fun θ' ↦ rolloutProb (rlorTSP3StepProb θ'))
          (totalTrajectoryReturn rlorTSP3StepReward))
        (stepwiseScoreSum (rlorTSP3StepProb 0) rlorTSP3StepReward b dLog) 0 ∧
      stepwiseScoreSum (rlorTSP3StepProb 0) rlorTSP3StepReward b dLog ≠ 0 ∧
      stepwiseUniformExpectation (T := 2) (rlorTSP3StepProb 0) rlorTSP3StepReward b dLog ≠
        stepwiseScoreSum (rlorTSP3StepProb 0) rlorTSP3StepReward b dLog) := by
  have hfeas_bench : ∀ t : ℕ,
      benchmarkCVRP3.IsFeasibleState (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy t) := by
    intro t
    induction t with
    | zero =>
      rw [cvrpRolloutState_zero]
      exact isFeasibleState_cvrpInitState isAdmissible_benchmarkCVRP3
    | succ t ih =>
      rw [cvrpRolloutState_succ]
      by_cases ht : t < 5
      · exact isFeasibleState_cvrpNextState isAdmissible_benchmarkCVRP3 ih
          (cvrpAllFinished_benchmarkCVRP3_four.1 t ht)
      · have hge5 : 5 ≤ t := Nat.le_of_not_lt ht
        have hu5 : benchmarkCVRP3Policy t = 0 := by
          cases t with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ m =>
              cases m with
              | zero => omega
              | succ m =>
                cases m with
                | zero => omega
                | succ m =>
                  cases m with
                  | zero => omega
                  | succ m => rfl
        have hfin4 : cvrpAllFinished (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 4) =
            true := cvrpAllFinished_benchmarkCVRP3_four.2.2.2.1
        have hfin_t : cvrpAllFinished (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy t) =
            true := by
          have hmono : ∀ d : ℕ, cvrpAllFinished
              (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy (4 + d)) = true := by
            intro d
            induction d with
            | zero => exact hfin4
            | succ d ihd =>
              rw [Nat.add_succ, cvrpRolloutState_succ]
              exact cvrpAllFinished_cvrpNextState_of_finished benchmarkCVRP3 ihd _
          have h4 : 4 + (t - 4) = t := by omega
          simpa [h4] using hmono (t - 4)
        exact isFeasibleState_cvrpNextState isAdmissible_benchmarkCVRP3 ih
          (by simp [hu5, hfin_t])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨isAdmissible_benchmarkCVRP3, benchmarkCVRP3Policy, rfl, hfeas_bench,
      fun t hFeas ht ↦ ?_, cvrpAllFinished_benchmarkCVRP3_four.2.2.2.1⟩,
    ⟨rlorAdamParams_isAdmissible, ppoClippedTerm_le_mul (1 / 5) r A⟩, ?_⟩
  · rw [tspOptLength_benchmarkTSP4]; norm_num
  · rw [tspOptLength_benchmarkTSP4, tspTourLength_benchmarkTSP4_swap23]; norm_num
  · exact sum_perm_attentionTSPRolloutProb_eq_one rlorTSP4Weights Real.tanh 0 benchmarkTSP4
  · exact (attentionTSPRolloutProb_pos_iff_bijective rlorTSP4Weights Real.tanh 0
      benchmarkTSP4 (⇑(1 : Equiv.Perm (Fin 4)))).mpr (Equiv.bijective _)
  · refine attentionTSPRolloutProb_eq_zero_of_not_bijective rlorTSP4Weights Real.tanh 0
      benchmarkTSP4 ?_
    intro hbij
    have hinj := hbij.1
    have h01 : (0 : Fin 4) = 1 := hinj (by simp)
    exact absurd h01 (by decide)
  · rw [mem_support_attentionCVRPStepPMF_iff]
    exact cvrpAllFinished_benchmarkCVRP3_four.1 t ht
  · have hexp0 : HasDerivAt Real.exp 1 0 := by simpa [Real.exp_zero] using Real.hasDerivAt_exp 0
    have hden0 : HasDerivAt (fun θ ↦ Real.exp θ + 2) 1 0 := hexp0.add_const 2
    have hne3 : Real.exp (0 : ℝ) + 2 ≠ 0 := by norm_num [Real.exp_zero]
    have hp : HasDerivAt (fun θ ↦ Real.exp θ / (Real.exp θ + 2)) (2 / 9) 0 :=
      (hexp0.div hden0 hne3).congr_deriv (by norm_num [Real.exp_zero])
    have hq : HasDerivAt (fun θ ↦ 1 / (Real.exp θ + 2)) (-1 / 9) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden0 hne3).congr_deriv (by norm_num [Real.exp_zero])
    let derivScalar : (t : Fin 3) → Fin 3 → ℝ
      | ⟨0, _⟩, a => if a = 1 then 2 / 9 else -1 / 9
      | ⟨1, _⟩, a => if a = 0 then 2 / 9 else -1 / 9
      | ⟨2, _⟩, _ => 0
    let dpStep : (t : Fin 3) → (Fin t.val → Fin 3) → Fin 3 → (ℝ →L[ℝ] ℝ) :=
      fun t _ a ↦ ContinuousLinearMap.toSpanSingleton ℝ (derivScalar t a)
    have hdiff : ∀ t h a, HasFDerivAt (fun θ' ↦ rlorTSP3StepProb θ' t h a) (dpStep t h a) 0 := by
      intro t h a
      fin_cases t <;> fin_cases a
      · exact hq.hasFDerivAt
      · exact hp.hasFDerivAt
      · exact hq.hasFDerivAt
      · exact hp.hasFDerivAt
      · exact hq.hasFDerivAt
      · exact hq.hasFDerivAt
      · exact (hasDerivAt_const (0 : ℝ) ((1 : ℝ) / 3)).hasFDerivAt
      · exact (hasDerivAt_const (0 : ℝ) ((1 : ℝ) / 3)).hasFDerivAt
      · exact (hasDerivAt_const (0 : ℝ) ((1 : ℝ) / 3)).hasFDerivAt
    have hexact := hasFDerivAt_expectedReturn_eq_stepwiseSum (T := 2) rlorTSP3StepReward b hdiff
      (rlorTSP3StepProb_pos 0) sum_rlorTSP3StepProb_eq_one
    have heq := hexact.unique rlorTSP3_expectedReturn_hasDerivAt_zero.hasFDerivAt
    refine ⟨dpStep, hexact, ?_, ?_⟩
    · intro h0
      have heval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (h0.symm.trans heq)
      simp only [zero_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at heval
      linarith [rlorTSP3_grad_pos]
    · intro hunif
      have hcol := smul_stepwiseUniformExpectation_eq_stepwiseScoreSum (T := 2)
        (rlorTSP3StepProb 0) rlorTSP3StepReward b
        (fun t h a ↦ (rlorTSP3StepProb 0 t h a)⁻¹ • dpStep t h a)
      rw [hunif, heq] at hcol
      have heval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcol
      simp only [smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at heval
      linarith [rlorTSP3_grad_pos]

end JointNonVacuityWitness

end Papers.arxiv_2303_13117
