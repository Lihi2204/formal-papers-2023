module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_17568.SampleComplexity
public import Papers.arxiv_2305_17568.SoftmaxPolicySmoothness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint Non-Vacuity Witness for Theorems 4.4 and 4.6

Constructs a concrete, non-degenerate $2$-agent binary Constrained Markov Decision Process
(`syntheticCMDP` on `lineGraph 2` with $\gamma = 1 / 4$ and genuine inter-agent transition
influence $M_{01} = 2$), a smooth $0$-hop factorized softmax policy over continuous parameters
$\Theta = \mathbb{R}^2$, nonlinear quadratic objective and feasibility utilities
(`apprenticeshipUtility` and `feasibilityConstraintUtility`), and a non-exact Q-evaluation
subroutine with $\Theta(1 / \sqrt{K})$ error, simultaneously satisfying Assumptions 3.2, 3.3
($\kappa = 0$), 4.1, 4.2, 4.3, and 4.5, and instantiating both `thm_convergence_zero_hop`
(Theorem 4.4) and `thm_sample_complexity_zero_hop` (Theorem 4.6).

## Main declarations

* `Papers.arxiv_2305_17568.exists_nontrivial_safeMARL_joint_witness`: joint non-vacuity witness
  verifying all assumptions simultaneously on a coupled $2$-agent CMDP and discharging both
  `thm_convergence_zero_hop` and `thm_sample_complexity_zero_hop`.

## Source correspondence

Supports the joint consistency of Assumptions 3.2, 3.3, 4.1–4.3, and 4.5 in `arXiv:2305.17568v1`
Section 3 and Section 4.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section JointWitness

private abbrev WState : Fin 2 → Type := fun _ ↦ Fin 2
private abbrev WAction : Fin 2 → Type := fun _ ↦ Fin 2
private abbrev WParam : Fin 2 → Type := fun _ ↦ ℝ

private def witnessMDP : MultiAgentCMDP 2 WState WAction :=
  syntheticCMDP 2 (PMF.pure fun _ ↦ 0) (1 / 4) (by norm_num) (by norm_num)

private def witnessProb : SafeMARLProblem 2 WState WAction where
  f := fun _ ↦ apprenticeshipUtility (0 : Fin 2 × Fin 2 → ℝ)
  g := fun _ ↦ feasibilityConstraintUtility (16 / 9 : ℝ) (0 : Fin 2 × Fin 2 → ℝ)

private def witnessPsi : ∀ _i : Fin 2, ℝ → GlobalState WState → Fin 2 → ℝ :=
  fun _i θi _s ai ↦ if ai = 1 then Real.sin θi else 0

private def witnessPolicy : ParamFactorizedPolicy WParam WState WAction :=
  factorizedSoftmaxPolicy witnessPsi

private def witnessEvalPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) <| by
    rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1

private def witnessEvalQ :
    Fin 2 → (i : Fin 2) → GlobalParam WParam → (Fin 2 × Fin 2 → ℝ) → ℕ →
      SubState WState (kHopNeighbors witnessMDP.graph 0 i) ×
        SubAction WAction (kHopNeighbors witnessMDP.graph 0 i) → ℝ :=
  fun ω i θ r K p ↦ (1 + (if ω = 0 then -(1 : ℝ) else 1) / Real.sqrt (K : ℝ)) *
    truncatedLocalRewardQValue witnessMDP (evalParamPolicy witnessPolicy θ) i 0 r
      (fun _ ↦ 0) (fun _ ↦ 0) p.1 p.2

private theorem witnessMDP_localTransition_zero_one (s : GlobalState WState)
    (a : GlobalAction WAction) :
    witnessMDP.localTransition 0 s a 1 = if s 1 = 1 then 1 else 0 := by
  dsimp only [witnessMDP]
  rw [syntheticCMDP_localTransition]
  exact syntheticLocalTransition_first_of_two_le (n := 2) (by norm_num) s a

private theorem witnessMDP_localTransition_one_one (s : GlobalState WState)
    (a : GlobalAction WAction) :
    witnessMDP.localTransition 1 s a 1 = if a 1 = 1 then 1 else 0 := by
  dsimp only [witnessMDP]
  rw [syntheticCMDP_localTransition]
  exact syntheticLocalTransition_last (n := 2) (by norm_num) s a

private theorem witnessMDP_localTransition_zero (i : Fin 2) (s : GlobalState WState)
    (a : GlobalAction WAction) :
    witnessMDP.localTransition i s a 0 = 1 - witnessMDP.localTransition i s a 1 := by
  dsimp only [witnessMDP]
  rw [syntheticCMDP_localTransition]
  exact syntheticLocalTransition_apply_zero 2 i s a

private theorem lineGraph2_reachable (i j : Fin 2) : (lineGraph 2).Reachable i j := by
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by simp [lineGraph_adj])
  · exact SimpleGraph.Adj.reachable (by simp [lineGraph_adj])
  · exact SimpleGraph.Reachable.refl 1

private theorem lineGraph2_dist_zero_one : (lineGraph 2).dist (0 : Fin 2) 1 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [lineGraph_adj])

private theorem witnessMDP_influence_zero_zero :
    transitionInfluenceEntry witnessMDP 0 0 = 0 := by
  refine le_antisymm ?_ (transitionInfluenceEntry_nonneg witnessMDP 0 0)
  rw [transitionInfluenceEntry_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨s, s', a, a', hs, _, rfl⟩
  have hs1 : s 1 = s' 1 := hs 1 (by decide)
  have h1 : witnessMDP.localTransition 0 s a 1 = witnessMDP.localTransition 0 s' a' 1 := by
    rw [witnessMDP_localTransition_zero_one, witnessMDP_localTransition_zero_one, hs1]
  have hterm : ∀ si : Fin 2,
      (witnessMDP.localTransition 0 s a si).toReal =
        (witnessMDP.localTransition 0 s' a' si).toReal := fun si ↦ by
    fin_cases si
    · change (witnessMDP.localTransition 0 s a 0).toReal =
        (witnessMDP.localTransition 0 s' a' 0).toReal
      rw [witnessMDP_localTransition_zero, witnessMDP_localTransition_zero, h1]
    · exact congrArg ENNReal.toReal h1
  simp [hterm]

private theorem witnessMDP_influence_one_zero :
    transitionInfluenceEntry witnessMDP 1 0 = 0 := by
  refine le_antisymm ?_ (transitionInfluenceEntry_nonneg witnessMDP 1 0)
  rw [transitionInfluenceEntry_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨s, s', a, a', _, ha, rfl⟩
  have ha1 : a 1 = a' 1 := ha 1 (by decide)
  have h1 : witnessMDP.localTransition 1 s a 1 = witnessMDP.localTransition 1 s' a' 1 := by
    rw [witnessMDP_localTransition_one_one, witnessMDP_localTransition_one_one, ha1]
  have hterm : ∀ si : Fin 2,
      (witnessMDP.localTransition 1 s a si).toReal =
        (witnessMDP.localTransition 1 s' a' si).toReal := fun si ↦ by
    fin_cases si
    · change (witnessMDP.localTransition 1 s a 0).toReal =
        (witnessMDP.localTransition 1 s' a' 0).toReal
      rw [witnessMDP_localTransition_zero, witnessMDP_localTransition_zero, h1]
    · exact congrArg ENNReal.toReal h1
  simp [hterm]

private theorem witnessMDP_influence_zero_one :
    transitionInfluenceEntry witnessMDP 0 1 = 2 := by
  refine le_antisymm (transitionInfluenceEntry_le_two witnessMDP 0 1) ?_
  let s : GlobalState WState := fun _ ↦ 1
  let s' : GlobalState WState := fun k ↦ if k = 1 then 0 else 1
  let a : GlobalAction WAction := fun _ ↦ 0
  have hs : ∀ k : Fin 2, k ≠ 1 → s k = s' k := fun k hk ↦ by simp [s, s', hk]
  have hbound := sum_abs_localTransition_sub_le_entry witnessMDP 0 1 (a := a) (a' := a)
    hs (fun _ _ ↦ rfl)
  have hval : ∑ si : Fin 2, |(witnessMDP.localTransition 0 s a si).toReal -
      (witnessMDP.localTransition 0 s' a si).toReal| = 2 := by
    rw [Fin.sum_univ_two]
    have h1s : witnessMDP.localTransition 0 s a 1 = 1 := by
      rw [witnessMDP_localTransition_zero_one]; simp [s]
    have h1s' : witnessMDP.localTransition 0 s' a 1 = 0 := by
      rw [witnessMDP_localTransition_zero_one]; simp [s']
    have h0s : witnessMDP.localTransition 0 s a 0 = 0 := by
      rw [witnessMDP_localTransition_zero, h1s]; simp
    have h0s' : witnessMDP.localTransition 0 s' a 0 = 1 := by
      rw [witnessMDP_localTransition_zero, h1s']; simp
    rw [h0s, h0s', h1s, h1s']
    norm_num
  linarith

private theorem witnessMDP_hasTransitionDecay : HasTransitionDecay witnessMDP 1 6 := by
  rw [hasTransitionDecay_def]
  have hgr : witnessMDP.graph = lineGraph 2 := syntheticCMDP_graph _ _ _ _ _
  have hdisc : witnessMDP.discount = 1 / 4 := syntheticCMDP_discount _ _ _ _ _
  have hreach : ∀ i j : Fin 2, witnessMDP.graph.Reachable i j := fun i j ↦ by
    rw [hgr]; exact lineGraph2_reachable i j
  refine ⟨by norm_num, by norm_num, by rw [hdisc]; norm_num,
    fun i j hnr ↦ absurd (hreach i j) hnr, fun i ↦ ?_⟩
  have hfilt : @Finset.filter (Fin 2) (fun j ↦ witnessMDP.graph.Reachable i j)
      (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ :=
    @Finset.filter_true_of_mem _ _ (fun _ ↦ Classical.propDecidable _) _ fun j _ ↦ hreach i j
  rw [hfilt, Fin.sum_univ_two]
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue]
    change Real.exp (1 * (witnessMDP.graph.dist 0 0 : ℝ)) *
          transitionInfluenceEntry witnessMDP 0 0 +
        Real.exp (1 * (witnessMDP.graph.dist 0 1 : ℝ)) *
          transitionInfluenceEntry witnessMDP 0 1 ≤ 6
    rw [witnessMDP_influence_zero_zero, witnessMDP_influence_zero_one, mul_zero, zero_add, hgr,
      lineGraph2_dist_zero_one]
    norm_num
    have hexp : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    linarith
  · dsimp only [Fin.mk_one, Fin.isValue]
    change Real.exp (1 * (witnessMDP.graph.dist 1 0 : ℝ)) *
          transitionInfluenceEntry witnessMDP 1 0 +
        Real.exp (1 * (witnessMDP.graph.dist 1 1 : ℝ)) *
          transitionInfluenceEntry witnessMDP 1 1 ≤ 6
    rw [witnessMDP_influence_one_zero, mul_zero, zero_add, SimpleGraph.dist_self]
    norm_num
    exact (transitionInfluenceEntry_le_two witnessMDP 1 1).trans (by norm_num)

private theorem witnessPolicy_isZeroHop : IsKHopParamPolicy witnessMDP 0 witnessPolicy := by
  rw [isKHopParamPolicy_def]
  intro θ
  rw [isKHopPolicy_iff]
  intro i s s' _
  simp only [evalParamPolicy_apply, witnessPolicy, factorizedSoftmaxPolicy_apply]
  ext ai
  rw [softmaxPolicy_apply, softmaxPolicy_apply]
  rfl

private theorem hasFDerivAt_sum_sq {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ ∑ p : ι, (x p) ^ 2)
      (∑ p : ι, (2 * lam p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p) lam := by
  have hterm : ∀ p : ι, HasFDerivAt (fun x : ι → ℝ ↦ (x p) ^ 2)
      ((2 * lam p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p) lam := fun p ↦ by
    have hp : HasFDerivAt (fun x : ι → ℝ ↦ x p)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p) lam :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p).hasFDerivAt
    have hmul := hp.mul hp
    convert hmul using 1
    · ext x; simp [sq]
    · ext v; simp; ring
  exact HasFDerivAt.fun_sum fun p _ ↦ hterm p

private theorem witnessProb_f_diff_and_grad (i : Fin 2) (lam : Fin 2 × Fin 2 → ℝ) :
    DifferentiableAt ℝ (witnessProb.f i) lam ∧
      eucGrad (witnessProb.f i) lam = fun q ↦ -lam q := by
  have hfeq : witnessProb.f i = fun x : Fin 2 × Fin 2 → ℝ ↦ -(1 / 2 : ℝ) * ∑ p, (x p) ^ 2 := by
    ext x; simp [witnessProb, apprenticeshipUtility_apply]
  have hf := (hasFDerivAt_sum_sq lam).const_mul (-(1 / 2 : ℝ))
  rw [← hfeq] at hf
  refine ⟨hf.differentiableAt, funext fun q ↦ ?_⟩
  rw [eucGrad_apply, hf.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single q (fun p _ hp ↦ by simp [Pi.single_eq_of_ne hp]) (by simp),
    Pi.single_eq_same]
  ring

private theorem witnessProb_g_diff_and_grad (i : Fin 2) (lam : Fin 2 × Fin 2 → ℝ) :
    DifferentiableAt ℝ (witnessProb.g i) lam ∧
      eucGrad (witnessProb.g i) lam = fun q ↦ -(2 * lam q) := by
  have hgeq : witnessProb.g i = fun x : Fin 2 × Fin 2 → ℝ ↦ (16 / 9 : ℝ) - ∑ p, (x p) ^ 2 := by
    ext x; simp [witnessProb, feasibilityConstraintUtility_apply]
  have hg : HasFDerivAt (fun x : Fin 2 × Fin 2 → ℝ ↦ (16 / 9 : ℝ) - ∑ p, (x p) ^ 2)
      ((0 : (Fin 2 × Fin 2 → ℝ) →L[ℝ] ℝ) -
        ∑ p : Fin 2 × Fin 2, (2 * lam p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Fin 2 ↦ ℝ) p) lam :=
    (hasFDerivAt_const (16 / 9 : ℝ) lam).sub (hasFDerivAt_sum_sq lam)
  rw [← hgeq] at hg
  refine ⟨hg.differentiableAt, funext fun q ↦ ?_⟩
  rw [eucGrad_apply, hg.fderiv]
  simp only [zero_sub, neg_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single q (fun p _ hp ↦ by simp [Pi.single_eq_of_ne hp]) (by simp),
    Pi.single_eq_same]
  ring

private theorem witnessProb_hasUtilityLipschitzGrad :
    HasUtilityLipschitzGrad witnessMDP witnessProb 2 := by
  rw [hasUtilityLipschitzGrad_iff]
  refine ⟨by norm_num, fun i ↦ ⟨fun lam _ ↦
    ⟨(witnessProb_f_diff_and_grad i lam).1, (witnessProb_g_diff_and_grad i lam).1⟩,
    fun lam₁ _ lam₂ _ ↦ ⟨?_, ?_⟩⟩⟩
  · rw [(witnessProb_f_diff_and_grad i lam₁).2, (witnessProb_f_diff_and_grad i lam₂).2,
      pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (localOccL2Norm_nonneg _))]
    intro q
    have hq : |(lam₁ - lam₂) q| ≤ localOccL2Norm (lam₁ - lam₂) :=
      abs_apply_le_localOccL2Norm (lam₁ - lam₂) q
    rw [Pi.sub_apply, Real.norm_eq_abs, show -lam₁ q - -lam₂ q = -((lam₁ - lam₂) q) by
      rw [Pi.sub_apply]; ring, abs_neg]
    linarith [localOccL2Norm_nonneg (lam₁ - lam₂)]
  · rw [(witnessProb_g_diff_and_grad i lam₁).2, (witnessProb_g_diff_and_grad i lam₂).2,
      pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (localOccL2Norm_nonneg _))]
    intro q
    have hq : |(lam₁ - lam₂) q| ≤ localOccL2Norm (lam₁ - lam₂) :=
      abs_apply_le_localOccL2Norm (lam₁ - lam₂) q
    rw [Pi.sub_apply, Real.norm_eq_abs, show -(2 * lam₁ q) - -(2 * lam₂ q) =
      -(2 * (lam₁ - lam₂) q) by rw [Pi.sub_apply]; ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

private theorem hasGradientAt_of_hasDerivAt_real {f : ℝ → ℝ} {g x : ℝ} (h : HasDerivAt f g x) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.hasFDerivAt using 1
  ext
  simp [InnerProductSpace.toDual_apply_apply]

private theorem gradient_witnessPsi (i : Fin 2) (θi : ℝ) (s : GlobalState WState) (ai : Fin 2) :
    gradient (fun θi' ↦ witnessPsi i θi' s ai) θi = if ai = 1 then Real.cos θi else 0 := by
  dsimp only [witnessPsi]
  split_ifs
  · exact (hasGradientAt_of_hasDerivAt_real (Real.hasDerivAt_sin θi)).gradient
  · exact (hasGradientAt_const (x := θi) (c := (0 : ℝ))).gradient

private theorem witnessPolicy_hasBoundedScoreAndSmoothUtilities :
    ∃ L_θ : ℝ, HasBoundedScoreAndSmoothUtilities witnessMDP witnessProb witnessPolicy Set.univ
      2 L_θ := by
  have hsm := softmax_hasBoundedScoreAndSmoothUtilities witnessMDP witnessProb witnessPsi
    witnessProb_hasUtilityLipschitzGrad (ℓψ₁ := 1) (ℓψ₂ := 1) zero_lt_one zero_le_one
    (fun i θi s ai ↦ by
      dsimp only [witnessPsi]; split_ifs
      · exact Real.differentiable_sin θi
      · exact differentiableAt_const 0)
    (fun i θi s ai ↦ by
      have heq : (fun θi' ↦ gradient (fun θi'' ↦ witnessPsi i θi'' s ai) θi') =
          fun θi' ↦ if ai = 1 then Real.cos θi' else 0 :=
        funext fun θi' ↦ gradient_witnessPsi i θi' s ai
      rw [heq]; split_ifs
      · exact Real.differentiable_cos θi
      · exact differentiableAt_const 0)
    (fun i θi s ai ↦ by
      rw [gradient_witnessPsi]; split_ifs
      · rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one θi
      · simp)
    (fun i θi s ai ↦ by
      have heq : (fun θi' ↦ gradient (fun θi'' ↦ witnessPsi i θi'' s ai) θi') =
          fun θi' ↦ if ai = 1 then Real.cos θi' else 0 :=
        funext fun θi' ↦ gradient_witnessPsi i θi' s ai
      rw [heq]; split_ifs
      · rw [(Real.hasDerivAt_cos θi).hasFDerivAt.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_neg]
        calc |v| * |Real.sin θi| = |Real.sin θi| * |v| := mul_comm _ _
          _ ≤ 1 * |v| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θi) (abs_nonneg v)
      · rw [fderiv_fun_const]; simp)
  dsimp only [witnessPolicy]
  simpa using hsm

private theorem witness_hasDualInteriorBound :
    HasDualInteriorBound witnessMDP witnessProb witnessPolicy Set.univ 1 := by
  let θStar : GlobalParam WParam := WithLp.toLp 2 fun _ : Fin 2 ↦ Real.pi / 2
  let μStar : Fin 2 → ℝ := fun _ ↦ 0
  rw [hasDualInteriorBound_iff]
  refine ⟨zero_lt_one, θStar, μStar, ?_, fun _ ↦ zero_lt_one⟩
  rw [isFOSP_iff]
  refine ⟨Set.mem_univ _, fun _ ↦ le_rfl, fun i ↦ ?_, fun _ ↦ mul_zero _, fun θ' _ ↦ ?_⟩
  · rw [SafeMARLProblem.constraintValue_def]
    simp only [witnessProb, feasibilityConstraintUtility_apply, Pi.zero_apply, sub_zero]
    rw [Fintype.sum_prod_type]
    have hsum := norm_two_sq_localOccupancy witnessMDP (evalParamPolicy witnessPolicy θStar) i
    have h16 : (1 - witnessMDP.discount)⁻¹ ^ 2 = (16 / 9 : ℝ) := by
      rw [witnessMDP, syntheticCMDP_discount]; norm_num
    linarith
  · have hgrad0 : gradient (fun θ'' ↦
        witnessProb.lagrangian witnessMDP (evalParamPolicy witnessPolicy θ'') μStar) θStar = 0 := by
      ext i
      have hpos : ∀ j s aj, 0 < (witnessPolicy j (θStar j) s aj).toReal :=
        fun j s aj ↦ factorizedSoftmaxPolicy_toReal_pos witnessPsi j (θStar j) s aj
      have hdiff : ∀ j s aj,
          DifferentiableAt ℝ (fun θj' ↦ (witnessPolicy j θj' s aj).toReal) (θStar j) :=
        fun j s aj ↦ by
          simp_rw [witnessPolicy, factorizedSoftmaxPolicy_apply]
          exact differentiableAt_softmaxPolicy_toReal _ (θStar j) s aj fun aj' ↦ by
            dsimp only [witnessPsi]; split_ifs
            · exact Real.differentiable_sin _
            · exact differentiableAt_const 0
      rw [gradient_lagrangianParam_apply witnessMDP witnessProb witnessPolicy θStar μStar hpos hdiff
        (fun j ↦ (witnessProb_f_diff_and_grad j _).1)
        (fun j ↦ (witnessProb_g_diff_and_grad j _).1) i]
      have hscore0 : ∀ s aj, localScore witnessPolicy i (θStar i) s aj = 0 := fun s aj ↦ by
        rw [localScore_def]
        simp_rw [witnessPolicy, factorizedSoftmaxPolicy_apply]
        rw [gradient_log_softmaxPolicy _ (θStar i) s aj fun aj' ↦ by
          dsimp only [witnessPsi]; split_ifs
          · exact Real.differentiable_sin _
          · exact differentiableAt_const 0]
        have hψ0 : ∀ aj' : Fin 2, gradient (fun θi' ↦ witnessPsi i θi' s aj') (θStar i) = 0 :=
          fun aj' ↦ by
            rw [gradient_witnessPsi]
            have hθi : θStar i = Real.pi / 2 := rfl
            rw [hθi, Real.cos_pi_div_two]
            simp
        simp [hψ0]
      simp [hscore0]
    rw [hgrad0, inner_zero_left]

private theorem witnessEvalQ_hasQEstimationAccuracy :
    HasQEstimationAccuracy witnessEvalPMF.toMeasure witnessMDP witnessPolicy 0
      (fun _ ↦ 0) (fun _ ↦ 0) Set.univ witnessEvalQ := by
  refine hasQEstimationAccuracy_of_pointwise (16 / 9 : ℝ) (by norm_num) fun ε₀ hε₀ ↦ ?_
  let K_eval : ℕ := max 1 (Nat.ceil ((16 / 9 : ℝ) / ε₀ ^ 2))
  have hK1 : 1 ≤ K_eval := le_max_left _ _
  have hK_le : (K_eval : ℝ) ≤ (16 / 9 : ℝ) / ε₀ ^ 2 + 1 := by
    push_cast [K_eval]
    exact max_le (le_add_of_nonneg_left (by positivity)) (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨K_eval, hK1, hK_le, Filter.Eventually.of_forall fun ω θ _ i r p ↦ ?_⟩
  have hK_ge : (16 / 9 : ℝ) / ε₀ ^ 2 ≤ (K_eval : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hsqrt_ge : (4 / 3 : ℝ) / ε₀ ≤ Real.sqrt (K_eval : ℝ) := by
    have hsq : ((4 / 3 : ℝ) / ε₀) ^ 2 = (16 / 9 : ℝ) / ε₀ ^ 2 := by ring
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 / 3) / ε₀), hsq]
    exact Real.sqrt_le_sqrt hK_ge
  have hsqrt_pos : 0 < Real.sqrt (K_eval : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK1))
  set qVal : ℝ := truncatedLocalRewardQValue witnessMDP (evalParamPolicy witnessPolicy θ) i 0 r
    (fun _ ↦ 0) (fun _ ↦ 0) p.1 p.2
  have hq : |qVal| ≤ (4 / 3 : ℝ) * ‖r‖ := by
    have hb := abs_truncatedLocalRewardQValue_le witnessMDP (evalParamPolicy witnessPolicy θ) i 0 r
      (M := ‖r‖) (fun q ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm r q)
      (fun _ ↦ 0) (fun _ ↦ 0) p.1 p.2
    have h1γ : 1 - witnessMDP.discount = (3 / 4 : ℝ) := by
      rw [witnessMDP, syntheticCMDP_discount]; norm_num
    rw [h1γ] at hb
    linarith
  have hcoef : |(if ω = 0 then -(1 : ℝ) else 1)| = 1 := by fin_cases ω <;> simp
  have herr : |witnessEvalQ ω i θ r K_eval p - qVal| =
      (1 / Real.sqrt (K_eval : ℝ)) * |qVal| := by
    change |(1 + (if ω = 0 then -(1 : ℝ) else 1) / Real.sqrt (K_eval : ℝ)) * qVal - qVal| = _
    rw [show (1 + (if ω = 0 then -(1 : ℝ) else 1) / Real.sqrt (K_eval : ℝ)) * qVal - qVal =
        ((if ω = 0 then -(1 : ℝ) else 1) / Real.sqrt (K_eval : ℝ)) * qVal by ring,
      abs_mul, abs_div, hcoef, abs_of_pos hsqrt_pos]
  rw [herr]
  calc (1 / Real.sqrt (K_eval : ℝ)) * |qVal|
      ≤ (1 / Real.sqrt (K_eval : ℝ)) * ((4 / 3 : ℝ) * ‖r‖) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = ‖r‖ * ((4 / 3 : ℝ) / Real.sqrt (K_eval : ℝ)) := by ring
    _ ≤ ‖r‖ * ε₀ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt_pos).mpr <| by
        have h1 := (div_le_iff₀ hε₀).mp hsqrt_ge
        linarith) (norm_nonneg r)

/-- Joint non-vacuity witness for Theorems 4.4 and 4.6: there exists a coupled $2$-agent binary
CMDP (`transitionInfluenceEntry mdp 0 1 = 2`, $\gamma = 1 / 4$), nonlinear quadratic utilities,
a smooth $0$-hop factorized softmax policy, and a $1 / \sqrt{K}$-accurate Q-evaluation oracle
over a nontrivial uniform two-point probability space `(Fin 2, P)` simultaneously satisfying
Assumptions 3.2, 3.3 ($\kappa = 0$), 4.1, 4.2, 4.3, and 4.5, on which both
`thm_convergence_zero_hop` and `thm_sample_complexity_zero_hop` yield explicit positive constants
and nontrivial FOSP convergence / sample-complexity guarantees. -/
theorem exists_nontrivial_safeMARL_joint_witness :
    ∃ (mdp : MultiAgentCMDP 2 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (prob : SafeMARLProblem 2 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (π : ParamFactorizedPolicy (fun _ : Fin 2 ↦ ℝ) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
      (evalQ : Fin 2 → (i : Fin 2) → GlobalParam (fun _ : Fin 2 ↦ ℝ) → (Fin 2 × Fin 2 → ℝ) → ℕ →
        SubState (fun _ ↦ Fin 2) (kHopNeighbors mdp.graph 0 i) ×
          SubAction (fun _ ↦ Fin 2) (kHopNeighbors mdp.graph 0 i) → ℝ)
      (L_θ M_r C₁ C₂ C_S : ℝ),
      mdp.discount = 1 / 4 ∧
      transitionInfluenceEntry mdp 0 1 = 2 ∧
      HasTransitionDecay mdp 1 6 ∧
      IsKHopParamPolicy mdp 0 π ∧
      HasUtilityLipschitzGrad mdp prob 2 ∧
      HasBoundedScoreAndSmoothUtilities mdp prob π Set.univ 2 L_θ ∧
      HasDualInteriorBound mdp prob π Set.univ 1 ∧
      (∀ ω : Fin 2, P {ω} = 1 / 2) ∧
      HasQEstimationAccuracy P mdp π 0 (fun _ ↦ 0) (fun _ ↦ 0) Set.univ evalQ ∧
      0 < M_r ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C_S ∧
      (∀ (eps δ : ℝ) (θ₀ : GlobalParam (fun _ : Fin 2 ↦ ℝ)) (μ₀ : EuclideanSpace ℝ (Fin 2)),
        0 < eps → eps ≤ 1 → 0 < δ → δ < 1 →
        let T := Nat.ceil (eps ^ (-(3 / 2 : ℝ)))
        let η_μ := eps ^ (-(1 / 2 : ℝ))
        let η_θ := alg1PrimalStep mdp.discount L_θ 1 M_r 2 η_μ
        let B := alg1BatchSize 2 T 1 eps δ
        let H := alg1EpisodeHorizon mdp.discount eps
        ∃ K_eval : ℕ, 1 ≤ T ∧ 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ K_eval ∧
          (T : ℝ) * ((B : ℝ) * (H : ℝ) + 2 * (K_eval : ℝ)) ≤
            C_S * eps ^ (-(7 / 2 : ℝ)) * Real.log (2 / eps) * Real.log (2 / (eps * δ)) ∧
          ∀ ω : Fin 2, 1 - δ ≤
            (alg1BatchSeqPMF mdp prob π 0 Set.univ 1 η_μ η_θ B H K_eval
              (evalQ ω) T θ₀).toMeasure.real
              { seq | ∃ tStar < T,
                let it := alg1Iterates mdp prob π 0 Set.univ 1 η_μ η_θ B H K_eval
                  (evalQ ω) T θ₀ μ₀ seq tStar
                let itNext := alg1Iterates mdp prob π 0 Set.univ 1 η_μ η_θ B H K_eval
                  (evalQ ω) T θ₀ μ₀ seq (tStar + 1)
                IsEpsFOSP mdp prob π Set.univ 1 it.1 itNext.2
                  (C₁ * eps + C₂ * (2 * mdp.discount * 6 * M_r / (2 - mdp.discount * 6)) ^ 2) }) ∧
      (∃ M_r' C₁' C₂' : ℝ, 0 < M_r' ∧ 0 < C₁' ∧ 0 < C₂' ∧
        ∀ (T : ℕ) (η_μ η_θ : ℝ) (θ : ℕ → GlobalParam (fun _ : Fin 2 ↦ ℝ))
          (μ : ℕ → EuclideanSpace ℝ (Fin 2)),
          1 ≤ T → η_μ = (T : ℝ) ^ (1 / 3 : ℝ) →
          η_θ = 1 / ((1 + 1) * L_θ + 4 * (M_r' * 2 / (1 - mdp.discount) ^ 2) ^ 2 * η_μ) →
          (∀ t < T, μ (t + 1) = dualUpdateStep 1 η_μ (exactDualGrad mdp prob π (θ t))) →
          (∀ t < T, θ (t + 1) = primalUpdateStep Set.univ η_θ (θ t)
            (exactTruncatedPolicyGrad mdp prob π 0 (fun _ ↦ 0) (fun _ ↦ 0)
              (θ t) (μ (t + 1)).ofLp)) →
          μ (T + 1) ∈ dualBox 2 1 →
          ∃ tStar < T,
            IsEpsFOSP mdp prob π Set.univ 1 (θ tStar) (μ (tStar + 1))
              (C₁' * (T : ℝ) ^ (-(2 / 3 : ℝ)) +
                C₂' * (2 * mdp.discount * 6 * M_r' / (2 - mdp.discount * 6)) ^ 2)) := by
  obtain ⟨L_θ, hpol⟩ := witnessPolicy_hasBoundedScoreAndSmoothUtilities
  obtain ⟨M_r, C₁, C₂, C_S, hMr_pos, hC₁_pos, hC₂_pos, hCS_pos, hsample⟩ :=
    thm_sample_complexity_zero_hop witnessMDP witnessProb witnessPolicy (fun _ ↦ 0) (fun _ ↦ 0)
      (by norm_num) witnessMDP_hasTransitionDecay witnessPolicy_isZeroHop
      witnessProb_hasUtilityLipschitzGrad hpol witness_hasDualInteriorBound isClosed_univ
      convex_univ witnessEvalPMF.toMeasure witnessEvalQ
      witnessEvalQ_hasQEstimationAccuracy zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨M_r', C₁', C₂', hMr'_pos, hC₁'_pos, hC₂'_pos, hexact⟩ :=
    thm_convergence_zero_hop witnessMDP witnessProb witnessPolicy (fun _ ↦ 0) (fun _ ↦ 0)
      (by norm_num) witnessMDP_hasTransitionDecay witnessPolicy_isZeroHop
      witnessProb_hasUtilityLipschitzGrad hpol witness_hasDualInteriorBound isClosed_univ
      convex_univ zero_lt_one
  have hP_half : ∀ ω : Fin 2, witnessEvalPMF.toMeasure {ω} = 1 / 2 := fun ω ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω)]
    rfl
  refine ⟨witnessMDP, witnessProb, witnessPolicy, witnessEvalPMF.toMeasure, inferInstance,
    witnessEvalQ, L_θ, M_r, C₁, C₂, C_S,
    syntheticCMDP_discount _ _ _ _ _,
    witnessMDP_influence_zero_one, witnessMDP_hasTransitionDecay, witnessPolicy_isZeroHop,
    witnessProb_hasUtilityLipschitzGrad, hpol, witness_hasDualInteriorBound, hP_half,
    witnessEvalQ_hasQEstimationAccuracy, hMr_pos, hC₁_pos, hC₂_pos, hCS_pos, ?_, ?_⟩
  · intro eps δ θ₀ μ₀ heps₀ heps₁ hδ₀ hδ₁
    obtain ⟨K_eval, hT1, hB1, hH1, hK1, _, hsc, hae⟩ :=
      hsample eps δ θ₀ μ₀ heps₀ heps₁ hδ₀ hδ₁ (Set.mem_univ θ₀)
    have h1 : (1 : ℝ) * eps ^ (-(3 / 2 : ℝ)) = eps ^ (-(3 / 2 : ℝ)) := one_mul _
    have h2 : (1 : ℝ) * eps ^ (-(1 / 2 : ℝ)) = eps ^ (-(1 / 2 : ℝ)) := one_mul _
    rw [h1] at hT1 hB1 hsc hae
    rw [h2] at hae
    have hprob_all : ∀ ω : Fin 2, 1 - δ ≤
        (alg1BatchSeqPMF witnessMDP witnessProb witnessPolicy 0 Set.univ 1 (eps ^ (-(1 / 2 : ℝ)))
          (alg1PrimalStep witnessMDP.discount L_θ 1 M_r 2 (eps ^ (-(1 / 2 : ℝ))))
          (alg1BatchSize 2 (Nat.ceil (eps ^ (-(3 / 2 : ℝ)))) 1 eps δ)
          (alg1EpisodeHorizon witnessMDP.discount eps) K_eval (witnessEvalQ ω)
          (Nat.ceil (eps ^ (-(3 / 2 : ℝ)))) θ₀).toMeasure.real
          { seq | ∃ tStar < Nat.ceil (eps ^ (-(3 / 2 : ℝ))),
            let it := alg1Iterates witnessMDP witnessProb witnessPolicy 0 Set.univ 1
              (eps ^ (-(1 / 2 : ℝ)))
              (alg1PrimalStep witnessMDP.discount L_θ 1 M_r 2 (eps ^ (-(1 / 2 : ℝ))))
              (alg1BatchSize 2 (Nat.ceil (eps ^ (-(3 / 2 : ℝ)))) 1 eps δ)
              (alg1EpisodeHorizon witnessMDP.discount eps) K_eval (witnessEvalQ ω)
              (Nat.ceil (eps ^ (-(3 / 2 : ℝ)))) θ₀ μ₀ seq tStar
            let itNext := alg1Iterates witnessMDP witnessProb witnessPolicy 0 Set.univ 1
              (eps ^ (-(1 / 2 : ℝ)))
              (alg1PrimalStep witnessMDP.discount L_θ 1 M_r 2 (eps ^ (-(1 / 2 : ℝ))))
              (alg1BatchSize 2 (Nat.ceil (eps ^ (-(3 / 2 : ℝ)))) 1 eps δ)
              (alg1EpisodeHorizon witnessMDP.discount eps) K_eval (witnessEvalQ ω)
              (Nat.ceil (eps ^ (-(3 / 2 : ℝ)))) θ₀ μ₀ seq (tStar + 1)
            IsEpsFOSP witnessMDP witnessProb witnessPolicy Set.univ 1 it.1 itNext.2
              (C₁ * eps + C₂ * (2 * witnessMDP.discount * 6 * M_r /
                (2 - witnessMDP.discount * 6)) ^ 2) } := fun ω ↦ by
      by_contra hnot
      have hzero : witnessEvalPMF.toMeasure {ω} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hae)
      rw [hP_half ω] at hzero
      norm_num at hzero
    exact ⟨K_eval, hT1, hB1, hH1, hK1, hsc, hprob_all⟩
  · refine ⟨M_r', C₁', C₂', hMr'_pos, hC₁'_pos, hC₂'_pos,
      fun T η_μ η_θ θ μ hT hη_μ hη_θ hμ hθ hμ_last ↦ ?_⟩
    obtain ⟨tStar, htStar, hθt, hμt, hgap⟩ :=
      hexact T η_μ η_θ θ μ hT (by simpa using hη_μ) hη_θ (Set.mem_univ _) hμ hθ hμ_last
    exact ⟨tStar, htStar, (isEpsFOSP_iff _ _ _ _ _ _ _ _).mpr ⟨hθt, hμt, hgap⟩⟩

end JointWitness

end Papers.arxiv_2305_17568
