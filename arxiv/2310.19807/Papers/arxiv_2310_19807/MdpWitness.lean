module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2310_19807.Convergence
public import Papers.arxiv_2310_19807.GeometricRollout

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical MDP Bridge and Trigonometric Non-Vacuity Witness

Bridges `Papers.arxiv_2310_19807` measurable-kernel MDP value functions (`actionValue`,
`stateValue`, `optimalReturn`) via `pmfKernel` to the canonical `PaperLib` Bellman fixed-point
operators (`ProbabilityTheory.bellmanActionVal`, `randPolicyValue`, `optValue`), constructs the
concrete 2-state, 4-action, 2-agent discounted trigonometric MDP witness satisfying Assumptions 4.1
and 4.2 jointly, and proves non-vacuous one-step `FedNPG-ADMM` convergence (`eps = 1 / 1000 <
‖∇ J(θ^0)‖^2`) and strictly reduced per-agent communication (`d = 2`).

## Main declarations

- **Canonical MDP bridge**: `pmfKernel`, `pmfKernel_apply`, `isMarkovKernel_pmfKernel`,
  `actionValue_eq_bellmanActionVal`, `stateValue_eq_randPolicyValue`,
  `optimalReturn_eq_sum_optValue`.
- **Trigonometric MDP witness**: `witnessTrans`, `witnessReward`, `witnessInit`, `witnessPolicy`,
  `witnessScore`, `witnessInitIterate`, `witnessOracleIterate`,
  `witness_joint_assumptions_satisfied`, `witness_fisher_posDef`,
  `witness_init_grad_norm_sq_ge`, `witness_fednpg_admm_convergence_nonvacuous`,
  `witness_init_sampleGrad_ne`, `witness_init_geomSampleGrad_ne`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2310_19807

local notation:100 "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:100 "Mat " d:arg => Matrix (Fin d) (Fin d) ℝ

/-! ### Bridge to `PaperLib` Bellman fixed-point value functions -/

section PaperLibMdpBridge

/-- Canonical Markov kernel `ProbabilityTheory.Kernel (S × A) S` induced by a `PMF`-valued
transition law `P : S → A → PMF S` on discrete countable measurable spaces. -/
@[expose]
noncomputable def pmfKernel {S A : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (P : S → A → PMF S) : ProbabilityTheory.Kernel (S × A) S where
  toFun p := (P p.1 p.2).toMeasure
  measurable' := Measurable.of_discrete

@[simp]
theorem pmfKernel_apply {S A : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (P : S → A → PMF S) (p : S × A) :
    pmfKernel P p = (P p.1 p.2).toMeasure := rfl

instance isMarkovKernel_pmfKernel {S A : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (P : S → A → PMF S) :
    ProbabilityTheory.IsMarkovKernel (pmfKernel P) :=
  ⟨fun p ↦ by rw [pmfKernel_apply]; infer_instance⟩

private theorem integral_pmf_toMeasure {S E : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF S) (f : S → E) :
    ∫ s : S, f s ∂(p.toMeasure) = ∑ s : S, (p s).toReal • f s := by
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton p s (MeasurableSet.singleton s)]

/-- Definitional bridge from `actionValue` to `ProbabilityTheory.bellmanActionVal`. -/
theorem actionValue_eq_bellmanActionVal {S A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A) (s : S) (a : A) :
    actionValue (pmfKernel P) r γ π s a =
      ProbabilityTheory.bellmanActionVal P r γ (stateValue (pmfKernel P) r γ π) s a := by
  rw [actionValue_def, ProbabilityTheory.bellmanActionVal_def, pmfKernel_apply,
    integral_pmf_toMeasure]
  simp only [smul_eq_mul]

section FiniteBridge

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- `stateValue (pmfKernel P) r γ π` coincides with the canonical Bellman contraction fixed point
`ProbabilityTheory.randPolicyValue P r hγ0 hγ1 π`. -/
theorem stateValue_eq_randPolicyValue (P : S → A → PMF S) {r : S → A → ℝ} {R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (π : S → PMF A) :
    stateValue (pmfKernel P) r γ π = ProbabilityTheory.randPolicyValue P r hγ0 hγ1 π := by
  refine ProbabilityTheory.randPolicyValue_unique P r hγ0 hγ1 π ?_
  ext s
  rw [ProbabilityTheory.randPolicyBellmanOp_apply]
  simp_rw [← actionValue_eq_bellmanActionVal]
  exact (stateValue_eq_sum_actionValue (pmfKernel P) hγ0 hγ1 hr0 hrR
    (fun _ ↦ Measurable.of_discrete) π (fun _ ↦ Measurable.of_discrete) s).symm

/-- `optimalReturn (pmfKernel P) r γ ρ.toMeasure` equals the `ρ`-expectation of the canonical
optimal Bellman fixed point `ProbabilityTheory.optValue P r hγ0 hγ1`. -/
theorem optimalReturn_eq_sum_optValue [Nonempty A] (P : S → A → PMF S) {r : S → A → ℝ}
    {R γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (ρ : PMF S) :
    optimalReturn (pmfKernel P) r γ ρ.toMeasure =
      ∑ s₀ : S, (ρ s₀).toReal * ProbabilityTheory.optValue P r hγ0 hγ1 s₀ := by
  have hret : ∀ π : S → PMF A, expectedReturn (pmfKernel P) r γ ρ.toMeasure π =
      ∑ s₀ : S, (ρ s₀).toReal * stateValue (pmfKernel P) r γ π s₀ := fun π ↦ by
    rw [expectedReturn_def, integral_pmf_toMeasure]
    simp only [smul_eq_mul]
  apply le_antisymm
  · rw [optimalReturn_def]
    set retSet := { J | ∃ (π : S → PMF A),
      (∀ a, Measurable (fun s ↦ (π s a).toReal)) ∧
        J = expectedReturn (pmfKernel P) r γ ρ.toMeasure π }
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hbdd : BddAbove retSet := ⟨R / (1 - γ), by
      rintro _ ⟨π, hπ, rfl⟩
      exact expectedReturn_le (pmfKernel P) hγ0 hγ1 hr0 hrR
        (fun _ ↦ Measurable.of_discrete) ρ.toMeasure π hπ⟩
    have hne : retSet.Nonempty := ⟨expectedReturn (pmfKernel P) r γ ρ.toMeasure
      (fun _ ↦ PMF.pure a₀), fun _ ↦ PMF.pure a₀, fun _ ↦ measurable_const, rfl⟩
    dsimp only
    split_ifs with hok
    · refine csSup_le hne ?_
      rintro _ ⟨π, _, rfl⟩
      rw [hret π, stateValue_eq_randPolicyValue P hγ0 hγ1 hr0 hrR π]
      exact Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul_of_nonneg_left
        (ProbabilityTheory.randPolicyValue_le_optValue P r hγ0 hγ1 π s₀) ENNReal.toReal_nonneg
    · exact absurd ⟨hbdd, hne⟩ hok
  · obtain ⟨dOpt, hdOpt⟩ := ProbabilityTheory.exists_policyValue_eq_optValue P r hγ0 hγ1
    have hpure : expectedReturn (pmfKernel P) r γ ρ.toMeasure (fun s ↦ PMF.pure (dOpt s)) =
        ∑ s₀ : S, (ρ s₀).toReal * ProbabilityTheory.optValue P r hγ0 hγ1 s₀ := by
      rw [hret, stateValue_eq_randPolicyValue P hγ0 hγ1 hr0 hrR,
        ProbabilityTheory.randPolicyValue_pure, hdOpt]
    rw [← hpure]
    exact expectedReturn_le_optimalReturn (pmfKernel P) hγ0 hγ1 hr0 hrR
      (fun _ ↦ Measurable.of_discrete) ρ.toMeasure (fun s ↦ PMF.pure (dOpt s))
      (fun _ ↦ Measurable.of_discrete)

end FiniteBridge

end PaperLibMdpBridge

/-! ### Genuine 2-state, 4-action trigonometric MDP witness satisfying Assumptions 4.1 & 4.2 -/

section TrigonometricMdpWitness

/-- Smooth trigonometric probability weights on `Fin 4`. -/
@[expose]
noncomputable def trigProb (t : ℝ) : Fin 4 → ℝ
  | 0 => 1 / 4 + (1 / 8) * Real.cos t
  | 1 => 1 / 4 - (1 / 8) * Real.cos t
  | 2 => 1 / 4 + (1 / 8) * Real.sin t
  | 3 => 1 / 4 - (1 / 8) * Real.sin t

theorem trigProb_zero (t : ℝ) : trigProb t 0 = 1 / 4 + (1 / 8) * Real.cos t := by rfl
theorem trigProb_one (t : ℝ) : trigProb t 1 = 1 / 4 - (1 / 8) * Real.cos t := by rfl
theorem trigProb_two (t : ℝ) : trigProb t 2 = 1 / 4 + (1 / 8) * Real.sin t := by rfl
theorem trigProb_three (t : ℝ) : trigProb t 3 = 1 / 4 - (1 / 8) * Real.sin t := by rfl

/-- Coordinate derivative of `trigProb` on `Fin 4`. -/
@[expose]
noncomputable def trigDeriv (t : ℝ) : Fin 4 → ℝ
  | 0 => -(1 / 8) * Real.sin t
  | 1 => (1 / 8) * Real.sin t
  | 2 => (1 / 8) * Real.cos t
  | 3 => -(1 / 8) * Real.cos t

theorem trigDeriv_zero (t : ℝ) : trigDeriv t 0 = -(1 / 8) * Real.sin t := by rfl
theorem trigDeriv_one (t : ℝ) : trigDeriv t 1 = (1 / 8) * Real.sin t := by rfl
theorem trigDeriv_two (t : ℝ) : trigDeriv t 2 = (1 / 8) * Real.cos t := by rfl
theorem trigDeriv_three (t : ℝ) : trigDeriv t 3 = -(1 / 8) * Real.cos t := by rfl

private theorem trigProb_bounds (t : ℝ) (a : Fin 4) :
    1 / 8 ≤ trigProb t a ∧ trigProb t a ≤ 3 / 8 := by
  have hc := abs_le.mp (Real.abs_cos_le_one t)
  have hs := abs_le.mp (Real.abs_sin_le_one t)
  fin_cases a <;> simp only [trigProb] <;> constructor <;> linarith

private theorem sum_trigProb (t : ℝ) : ∑ a : Fin 4, trigProb t a = 1 := by
  rw [Fin.sum_univ_four]
  simp only [trigProb]
  ring

private theorem abs_trigDeriv_le (t : ℝ) (a : Fin 4) : |trigDeriv t a| ≤ 1 / 8 := by
  have hc := Real.abs_cos_le_one t
  have hs := Real.abs_sin_le_one t
  fin_cases a <;> simp only [trigDeriv, abs_mul, abs_neg] <;> norm_num <;> linarith

private theorem hasDerivAt_trigProb (t : ℝ) (a : Fin 4) :
    HasDerivAt (fun x ↦ trigProb x a) (trigDeriv t a) t := by
  fin_cases a <;> simp only [trigProb, trigDeriv]
  · convert (hasDerivAt_const t (1 / 4 : ℝ)).add ((Real.hasDerivAt_cos t).const_mul (1 / 8 : ℝ))
      using 1; ring
  · convert (hasDerivAt_const t (1 / 4 : ℝ)).sub ((Real.hasDerivAt_cos t).const_mul (1 / 8 : ℝ))
      using 1; ring
  · convert (hasDerivAt_const t (1 / 4 : ℝ)).add ((Real.hasDerivAt_sin t).const_mul (1 / 8 : ℝ))
      using 1; ring
  · convert (hasDerivAt_const t (1 / 4 : ℝ)).sub ((Real.hasDerivAt_sin t).const_mul (1 / 8 : ℝ))
      using 1; ring

private theorem trigProb_sub_le (t₁ t₂ : ℝ) (a : Fin 4) :
    |trigProb t₁ a - trigProb t₂ a| ≤ (1 / 8) * |t₁ - t₂| := by
  have hcos : |Real.cos t₁ - Real.cos t₂| ≤ |t₁ - t₂| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul t₁ t₂
  have hsin : |Real.sin t₁ - Real.sin t₂| ≤ |t₁ - t₂| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul t₁ t₂
  fin_cases a <;> simp only [trigProb]
  · rw [show (1 / 4 + 1 / 8 * Real.cos t₁) - (1 / 4 + 1 / 8 * Real.cos t₂) =
        1 / 8 * (Real.cos t₁ - Real.cos t₂) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  · rw [show (1 / 4 - 1 / 8 * Real.cos t₁) - (1 / 4 - 1 / 8 * Real.cos t₂) =
        -(1 / 8 * (Real.cos t₁ - Real.cos t₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num)]
    linarith
  · rw [show (1 / 4 + 1 / 8 * Real.sin t₁) - (1 / 4 + 1 / 8 * Real.sin t₂) =
        1 / 8 * (Real.sin t₁ - Real.sin t₂) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  · rw [show (1 / 4 - 1 / 8 * Real.sin t₁) - (1 / 4 - 1 / 8 * Real.sin t₂) =
        -(1 / 8 * (Real.sin t₁ - Real.sin t₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num)]
    linarith

private theorem trigDeriv_sub_le (t₁ t₂ : ℝ) (a : Fin 4) :
    |trigDeriv t₁ a - trigDeriv t₂ a| ≤ (1 / 8) * |t₁ - t₂| := by
  have hcos : |Real.cos t₁ - Real.cos t₂| ≤ |t₁ - t₂| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul t₁ t₂
  have hsin : |Real.sin t₁ - Real.sin t₂| ≤ |t₁ - t₂| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul t₁ t₂
  fin_cases a <;> simp only [trigDeriv]
  · rw [show -(1 / 8) * Real.sin t₁ - -(1 / 8) * Real.sin t₂ =
        -(1 / 8 * (Real.sin t₁ - Real.sin t₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num)]
    linarith
  · rw [show 1 / 8 * Real.sin t₁ - 1 / 8 * Real.sin t₂ =
        1 / 8 * (Real.sin t₁ - Real.sin t₂) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  · rw [show 1 / 8 * Real.cos t₁ - 1 / 8 * Real.cos t₂ =
        1 / 8 * (Real.cos t₁ - Real.cos t₂) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  · rw [show -(1 / 8) * Real.cos t₁ - -(1 / 8) * Real.cos t₂ =
        -(1 / 8 * (Real.cos t₁ - Real.cos t₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num)]
    linarith

private theorem sum_trigDeriv_sq_div_trigProb_ge (t : ℝ) :
    (1 / 12 : ℝ) ≤ ∑ a : Fin 4, trigDeriv t a ^ 2 / trigProb t a := by
  have hterm : ∀ a : Fin 4, (8 / 3 : ℝ) * trigDeriv t a ^ 2 ≤ trigDeriv t a ^ 2 / trigProb t a := by
    intro a
    have hp := trigProb_bounds t a
    rw [show (8 / 3 : ℝ) * trigDeriv t a ^ 2 = trigDeriv t a ^ 2 / (3 / 8) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hp.2
  refine le_trans ?_ (Finset.sum_le_sum fun a _ ↦ hterm a)
  rw [← Finset.mul_sum, Fin.sum_univ_four]
  simp only [trigDeriv]
  have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  nlinarith

/-- Action-dependent deterministic transition kernel for the 2-state, 4-action MDP witness:
action `0` enters state `0`, while actions `1, 2, 3` enter state `1`. -/
noncomputable def witnessTrans (_s : Fin 2) (a : Fin 4) : PMF (Fin 2) :=
  if a = 0 then PMF.pure 0 else PMF.pure 1

theorem witnessTrans_apply (s : Fin 2) (a : Fin 4) :
    witnessTrans s a = if a = 0 then PMF.pure 0 else PMF.pure 1 := by rfl

/-- Bounded nonnegative reward `witnessReward s a ∈ [0, 1]` awarding `1` for action `0` and `0`
otherwise. -/
noncomputable def witnessReward (_s : Fin 2) (a : Fin 4) : ℝ :=
  if a = 0 then 1 else 0

theorem witnessReward_apply (s : Fin 2) (a : Fin 4) :
    witnessReward s a = if a = 0 then 1 else 0 := by rfl

/-- Uniform initial state distribution on `Fin 2`. -/
noncomputable def witnessInit : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2 : ℝ)) <| by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem witnessInit_apply (s : Fin 2) :
    witnessInit s = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [witnessInit, PMF.ofFintype_apply]

theorem witnessInit_toReal (s : Fin 2) : (witnessInit s).toReal = 1 / 2 := by
  rw [witnessInit_apply, ENNReal.toReal_ofReal (by norm_num)]

/-- Smooth trigonometric stochastic policy `π_θ(a | s)` parameterized by `θ ∈ Euc 2`. -/
noncomputable def witnessPolicy (θ : Euc 2) (s : Fin 2) : PMF (Fin 4) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (trigProb (WithLp.ofLp θ s) a)) <| by
    have hnn : ∀ a ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ trigProb (WithLp.ofLp θ s) a :=
      fun a _ ↦ by linarith [(trigProb_bounds (WithLp.ofLp θ s) a).1]
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, sum_trigProb, ENNReal.ofReal_one]

/-- Exact score function `∇_θ log witnessPolicy θ s a` on `Euc 2`. -/
noncomputable def witnessScore (θ : Euc 2) (s : Fin 2) (a : Fin 4) : Euc 2 :=
  (trigDeriv (WithLp.ofLp θ s) a / trigProb (WithLp.ofLp θ s) a) • EuclideanSpace.single s 1

theorem witnessScore_apply (θ : Euc 2) (s : Fin 2) (a : Fin 4) :
    witnessScore θ s a =
      (trigDeriv (WithLp.ofLp θ s) a / trigProb (WithLp.ofLp θ s) a) •
        EuclideanSpace.single s 1 := by rfl

theorem witnessPolicy_toReal (θ : Euc 2) (s : Fin 2) (a : Fin 4) :
    (witnessPolicy θ s a).toReal = trigProb (WithLp.ofLp θ s) a := by
  rw [witnessPolicy, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  linarith [(trigProb_bounds (WithLp.ofLp θ s) a).1]

theorem witnessReward_measurable (a : Fin 4) : Measurable (fun s ↦ witnessReward s a) :=
  Measurable.of_discrete

theorem witnessPolicy_measurable (θ : Euc 2) (a : Fin 4) :
    Measurable (fun s ↦ (witnessPolicy θ s a).toReal) :=
  Measurable.of_discrete

theorem witnessScore_measurable (θ : Euc 2) (a : Fin 4) :
    Measurable (fun s ↦ witnessScore θ s a) :=
  Measurable.of_discrete

theorem norm_single_fin2 (s : Fin 2) :
    ‖EuclideanSpace.single s (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 s

theorem ofLp_single_fin2 (s j : Fin 2) :
    WithLp.ofLp (EuclideanSpace.single s (1 : ℝ)) j = if j = s then 1 else 0 := by
  have h := EuclideanSpace.inner_single_left j (1 : ℝ) (EuclideanSpace.single s (1 : ℝ))
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  rw [conj_trivial, one_mul] at h
  rw [← h]
  by_cases hjs : j = s
  · subst hjs; simp [horth.1 j]
  · simp [hjs, horth.2 hjs]

theorem witness_stateVisitation_ge (θ : Euc 2) (s : Fin 2) :
    (1 / 4 : ℝ) ≤
      (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ)).real {s} := by
  have hprob : IsProbabilityMeasure
      (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ)) :=
    isProbabilityMeasure_stateVisitationMeasure (pmfKernel witnessTrans) (by norm_num)
      (by norm_num) witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  rw [measureReal_def]
  have hle : ENNReal.ofReal (1 / 4 : ℝ) ≤
      stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ) {s} := by
    rw [stateVisitationMeasure_def, Measure.sum_apply _ (measurableSet_singleton s)]
    refine le_trans ?_ (le_tsum _ 0)
    rw [smul_apply, smul_eq_mul, pow_zero, mul_one,
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      Measure.bind_apply (measurableSet_singleton s)
        (measurable_stateDist (pmfKernel witnessTrans) (witnessPolicy θ)
          (witnessPolicy_measurable θ) 0).aemeasurable]
    simp_rw [stateDist_zero, Measure.dirac_apply' _ (measurableSet_singleton s)]
    rw [lintegral_indicator_one (measurableSet_singleton s),
      PMF.toMeasure_apply_singleton witnessInit s (measurableSet_singleton s),
      witnessInit, PMF.ofFintype_apply, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc (1 / 4 : ℝ) = (ENNReal.ofReal (1 / 4 : ℝ)).toReal :=
    (ENNReal.toReal_ofReal (by norm_num)).symm
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) hle

private theorem hasFDerivAt_coord (s : Fin 2) (θ : Euc 2) :
    HasFDerivAt (fun θ' : Euc 2 ↦ WithLp.ofLp θ' s)
      (innerSL ℝ (EuclideanSpace.single s (1 : ℝ))) θ := by
  have heq : (fun θ' : Euc 2 ↦ WithLp.ofLp θ' s) =
      innerSL ℝ (EuclideanSpace.single s (1 : ℝ)) := by
    ext θ'; simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [heq]
  exact ContinuousLinearMap.hasFDerivAt _

/-- Joint verification of Assumptions 4.1 (`r ∈ [0, 1]`, differentiable scores with `G = 1`,
`M = 4`) and 4.2 (`F(θ) ≽ (1/48) I`) for `pmfKernel witnessTrans, witnessReward,
witnessInit.toMeasure, witnessPolicy, witnessScore` at `γ = 1/2`. -/
theorem witness_joint_assumptions_satisfied :
    (∀ s a, 0 ≤ witnessReward s a ∧ witnessReward s a ≤ 1) ∧
    (∀ θ s a, HasFDerivAt (fun θ' ↦ (witnessPolicy θ' s a).toReal)
      (innerSL ℝ ((witnessPolicy θ s a).toReal • witnessScore θ s a)) θ) ∧
    (∀ θ s a, ‖witnessScore θ s a‖ ≤ 1) ∧
    (∀ θ₁ θ₂ s a, ‖witnessScore θ₁ s a - witnessScore θ₂ s a‖ ≤ 4 * ‖θ₁ - θ₂‖) ∧
    (∀ θ (v : Euc 2), (1 / 48 : ℝ) * ‖v‖ ^ 2 ≤
      ⟪v, matVec (fisherMatrix (visitationMeasure (pmfKernel witnessTrans) (1 / 2)
        witnessInit.toMeasure (witnessPolicy θ)) (witnessScore θ)) v⟫) := by
  have hr : ∀ s a, 0 ≤ witnessReward s a ∧ witnessReward s a ≤ 1 := fun _ a ↦ by
    by_cases ha : a = 0 <;> simp [witnessReward, ha]
  have hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (witnessPolicy θ' s a).toReal)
      (innerSL ℝ ((witnessPolicy θ s a).toReal • witnessScore θ s a)) θ := fun θ s a ↦ by
    simp_rw [witnessPolicy_toReal]
    have hcomp := (hasDerivAt_trigProb (WithLp.ofLp θ s) a).comp_hasFDerivAt θ
      (hasFDerivAt_coord s θ)
    have hp_pos : 0 < trigProb (WithLp.ofLp θ s) a := by
      linarith [(trigProb_bounds (WithLp.ofLp θ s) a).1]
    have hlin : trigDeriv (WithLp.ofLp θ s) a •
        innerSL ℝ (EuclideanSpace.single s (1 : ℝ)) =
        innerSL ℝ (trigProb (WithLp.ofLp θ s) a • witnessScore θ s a) := by
      rw [← map_smul (innerSL ℝ), witnessScore, smul_smul, mul_div_cancel₀ _ hp_pos.ne']
    rwa [hlin] at hcomp
  have hG : ∀ θ s a, ‖witnessScore θ s a‖ ≤ 1 := fun θ s a ↦ by
    have hp := (trigProb_bounds (WithLp.ofLp θ s) a).1
    have hd := abs_trigDeriv_le (WithLp.ofLp θ s) a
    rw [witnessScore, norm_smul, norm_single_fin2, Real.norm_eq_abs, mul_one, abs_div,
      abs_of_pos (by linarith : 0 < trigProb (WithLp.ofLp θ s) a), div_le_one (by linarith)]
    exact hd.trans hp
  have hM : ∀ θ₁ θ₂ s a, ‖witnessScore θ₁ s a - witnessScore θ₂ s a‖ ≤ 4 * ‖θ₁ - θ₂‖ := by
    intro θ₁ θ₂ s a
    set t₁ := WithLp.ofLp θ₁ s; set t₂ := WithLp.ofLp θ₂ s
    have hp₁ := trigProb_bounds t₁ a; have hp₂ := trigProb_bounds t₂ a
    have hd₂ := abs_trigDeriv_le t₂ a
    have hp₁_pos : 0 < trigProb t₁ a := by linarith [hp₁.1]
    have hp₂_pos : 0 < trigProb t₂ a := by linarith [hp₂.1]
    have hnum : |trigDeriv t₁ a * trigProb t₂ a - trigDeriv t₂ a * trigProb t₁ a| ≤
        (1 / 16 : ℝ) * |t₁ - t₂| := by
      have hid : trigDeriv t₁ a * trigProb t₂ a - trigDeriv t₂ a * trigProb t₁ a =
          (trigDeriv t₁ a - trigDeriv t₂ a) * trigProb t₂ a +
            trigDeriv t₂ a * (trigProb t₂ a - trigProb t₁ a) := by ring
      rw [hid]
      have ha : |(trigDeriv t₁ a - trigDeriv t₂ a) * trigProb t₂ a| ≤
          (1 / 8 * |t₁ - t₂|) * (3 / 8) := by
        rw [abs_mul, abs_of_pos hp₂_pos]
        exact mul_le_mul (trigDeriv_sub_le t₁ t₂ a) hp₂.2 hp₂_pos.le (by positivity)
      have hb : |trigDeriv t₂ a * (trigProb t₂ a - trigProb t₁ a)| ≤
          (1 / 8) * (1 / 8 * |t₁ - t₂|) := by
        rw [abs_mul]
        exact mul_le_mul hd₂ (by rw [abs_sub_comm]; exact trigProb_sub_le t₁ t₂ a)
          (abs_nonneg _) (by norm_num)
      linarith [abs_add_le ((trigDeriv t₁ a - trigDeriv t₂ a) * trigProb t₂ a)
        (trigDeriv t₂ a * (trigProb t₂ a - trigProb t₁ a))]
    have hden : (1 / 64 : ℝ) ≤ trigProb t₁ a * trigProb t₂ a := by nlinarith [hp₁.1, hp₂.1]
    have hquot : |trigDeriv t₁ a / trigProb t₁ a - trigDeriv t₂ a / trigProb t₂ a| ≤
        4 * |t₁ - t₂| := by
      rw [div_sub_div _ _ hp₁_pos.ne' hp₂_pos.ne', abs_div,
        abs_of_pos (mul_pos hp₁_pos hp₂_pos), mul_comm (trigProb t₁ a) (trigDeriv t₂ a)]
      refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden).trans ?_
      linarith [show |trigDeriv t₁ a * trigProb t₂ a - trigDeriv t₂ a * trigProb t₁ a| /
          (1 / 64 : ℝ) =
          64 * |trigDeriv t₁ a * trigProb t₂ a - trigDeriv t₂ a * trigProb t₁ a| by ring]
    have hcoord : |t₁ - t₂| ≤ ‖θ₁ - θ₂‖ := by
      simpa [t₁, t₂] using PiLp.norm_apply_le (θ₁ - θ₂) s
    rw [witnessScore, witnessScore, ← sub_smul, norm_smul, norm_single_fin2, Real.norm_eq_abs,
      mul_one]
    exact hquot.trans (by linarith)
  refine ⟨hr, hgrad, hG, hM, fun θ v ↦ ?_⟩
  have hprob_vis : IsProbabilityMeasure
      (visitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ)) :=
    isProbabilityMeasure_visitationMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  have hprob_sv : IsProbabilityMeasure
      (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ)) :=
    isProbabilityMeasure_stateVisitationMeasure (pmfKernel witnessTrans) (by norm_num)
      (by norm_num) witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  have h_int := integrable_fisherMatrix_entry_of_forall
    (visitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
      (witnessPolicy θ))
    (witnessScore_measurable θ) (hG θ)
  rw [inner_fisherMatrix_eq h_int]
  have hf_bd : ∀ p : Fin 2 × Fin 4, ‖⟪witnessScore θ p.1 p.2, v⟫ ^ 2‖ ≤ ‖v‖ ^ 2 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs : |⟪witnessScore θ p.1 p.2, v⟫| ≤ ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hG θ p.1 p.2))
    exact (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg v)] using hcs))
  rw [integral_visitationMeasure_eq_state (pmfKernel witnessTrans) (by norm_num) (by norm_num)
    witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
    (Measurable.of_discrete).stronglyMeasurable hf_bd,
    integral_fintype .of_finite]
  have hterm : ∀ s : Fin 2, (1 / 48 : ℝ) * WithLp.ofLp v s ^ 2 ≤
      (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ)).real {s} •
        ∑ a : Fin 4, (witnessPolicy θ s a).toReal • ⟪witnessScore θ s a, v⟫ ^ 2 := by
    intro s
    have hsv_ge := witness_stateVisitation_ge θ s
    have hinner_a (a : Fin 4) : ⟪witnessScore θ s a, v⟫ =
        (trigDeriv (WithLp.ofLp θ s) a / trigProb (WithLp.ofLp θ s) a) * WithLp.ofLp v s := by
      rw [witnessScore, inner_smul_left, RCLike.conj_to_real,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    have hfactor : ∑ a : Fin 4, (witnessPolicy θ s a).toReal • ⟪witnessScore θ s a, v⟫ ^ 2 =
        WithLp.ofLp v s ^ 2 *
          ∑ a : Fin 4, trigDeriv (WithLp.ofLp θ s) a ^ 2 / trigProb (WithLp.ofLp θ s) a := by
      simp_rw [smul_eq_mul, witnessPolicy_toReal, hinner_a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hp_pos : 0 < trigProb (WithLp.ofLp θ s) a := by
        linarith [(trigProb_bounds (WithLp.ofLp θ s) a).1]
      field_simp [hp_pos.ne']
    rw [smul_eq_mul, hfactor]
    have hprod := mul_le_mul hsv_ge (sum_trigDeriv_sq_div_trigProb_ge (WithLp.ofLp θ s))
      (by norm_num) (by linarith)
    have hmul_v := mul_le_mul_of_nonneg_right hprod (sq_nonneg (WithLp.ofLp v s))
    linarith
  have hnorm : ∑ s : Fin 2, WithLp.ofLp v s ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  calc (1 / 48 : ℝ) * ‖v‖ ^ 2 = ∑ s : Fin 2, (1 / 48 : ℝ) * WithLp.ofLp v s ^ 2 := by
        rw [← Finset.mul_sum, hnorm]
    _ ≤ _ := Finset.sum_le_sum fun s _ ↦ hterm s

/-- The witness Fisher information matrix is positive definite everywhere on `Euc 2`. -/
theorem witness_fisher_posDef (θ : Euc 2) :
    (fisherMatrix (visitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
      (witnessPolicy θ)) (witnessScore θ)).PosDef :=
  posDef_of_quadratic_lower_bound (fisherMatrix_isHermitian _ _) (by norm_num)
    (witness_joint_assumptions_satisfied.2.2.2.2 θ)

/-- Initial non-degenerate iterate `st0` for the witness with nonzero gradient (`θ₀ = (π/2, π/2)`),
nonzero local direction disagreement (`yᵢ`), and nonzero dual multipliers (`λᵢ`). -/
noncomputable def witnessInitIterate : FedNpgAdmmIterate (Fin 2) 2 :=
  let yi0 : Fin 2 → Euc 2 := ![EuclideanSpace.single 0 1, -(EuclideanSpace.single 0 1)]
  let lam0 : Fin 2 → Euc 2 := ![EuclideanSpace.single 1 1, -(EuclideanSpace.single 1 1)]
  { theta := WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2)
    y := serverUpdate yi0
    yi := yi0
    lam := lam0 }

/-- Exact-oracle `FedNPG-ADMM` trajectory on the concrete trigonometric MDP witness. -/
noncomputable def witnessOracleIterate (η : ℝ) : ℕ → FedNpgAdmmIterate (Fin 2) 2
  | 0 => witnessInitIterate
  | k + 1 =>
    let st := witnessOracleIterate η k
    let Fk := fisherMatrix (visitationMeasure (pmfKernel witnessTrans) (1 / 2)
      witnessInit.toMeasure (witnessPolicy st.theta)) (witnessScore st.theta)
    let gk := mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
      witnessInit.toMeasure (witnessPolicy st.theta) (witnessScore st.theta)
    fedNpgAdmmConstStep (fun _ : Fin 2 ↦ Fk) (fun _ : Fin 2 ↦ gk) (1 ^ 2) η st

@[simp] theorem witnessOracleIterate_zero (η : ℝ) :
    witnessOracleIterate η 0 = witnessInitIterate := by rfl

@[simp] theorem witnessOracleIterate_succ (η : ℝ) (k : ℕ) :
    witnessOracleIterate η (k + 1) =
      let st := witnessOracleIterate η k
      let Fk := fisherMatrix (visitationMeasure (pmfKernel witnessTrans) (1 / 2)
        witnessInit.toMeasure (witnessPolicy st.theta)) (witnessScore st.theta)
      let gk := mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
        witnessInit.toMeasure (witnessPolicy st.theta) (witnessScore st.theta)
      fedNpgAdmmConstStep (fun _ : Fin 2 ↦ Fk) (fun _ : Fin 2 ↦ gk) (1 ^ 2) η st := by rfl

theorem witness_stepExpectedReward_quarter {θ : Euc 2}
    (hcos : ∀ s, Real.cos (WithLp.ofLp θ s) = 0) (t : ℕ) (s₀ : Fin 2) :
    stepExpectedReward (pmfKernel witnessTrans) witnessReward (witnessPolicy θ) t s₀ =
      1 / 4 := by
  have hpi0 : ∀ s, (witnessPolicy θ s 0).toReal = 1 / 4 := fun s ↦ by
    rw [witnessPolicy_toReal, trigProb, hcos s]; norm_num
  have hr_int : Integrable (fun p : Fin 2 × Fin 4 ↦ witnessReward p.1 p.2)
      (stateActionDist (pmfKernel witnessTrans) (witnessPolicy θ) t s₀) := by
    have := isProbabilityMeasure_stateActionDist (pmfKernel witnessTrans) (witnessPolicy θ)
      (witnessPolicy_measurable θ) t s₀
    exact Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; by_cases ha : p.2 = 0 <;> simp [witnessReward, ha])
  have hprob : IsProbabilityMeasure
      (stateDist (pmfKernel witnessTrans) (witnessPolicy θ) t s₀) :=
    isProbabilityMeasure_stateDist (pmfKernel witnessTrans) (witnessPolicy θ)
      (witnessPolicy_measurable θ) t s₀
  rw [stepExpectedReward_def,
    integral_stateActionDist (pmfKernel witnessTrans) (witnessPolicy θ)
      (witnessPolicy_measurable θ) t s₀ (Measurable.of_discrete).stronglyMeasurable hr_int]
  have hrow : ∀ s : Fin 2, ∑ a : Fin 4, (witnessPolicy θ s a).toReal • witnessReward s a =
      (1 / 4 : ℝ) := fun s ↦ by
    rw [Fin.sum_univ_four]; simp [smul_eq_mul, witnessReward, hpi0 s]
  simp_rw [hrow, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem witness_init_grad_norm_sq_ge :
    (1 / 256 : ℝ) ≤ ‖mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
      witnessInit.toMeasure (witnessPolicy witnessInitIterate.theta)
      (witnessScore witnessInitIterate.theta)‖ ^ 2 := by
  have hcos : ∀ s, Real.cos (WithLp.ofLp witnessInitIterate.theta s) = 0 := fun _ ↦ by
    simp [witnessInitIterate, Real.cos_pi_div_two]
  have hsv0 := witness_stateVisitation_ge witnessInitIterate.theta 0
  have hV_eq : stateValue (pmfKernel witnessTrans) witnessReward (1 / 2)
      (witnessPolicy witnessInitIterate.theta) 0 =
      stateValue (pmfKernel witnessTrans) witnessReward (1 / 2)
        (witnessPolicy witnessInitIterate.theta) 1 := by
    simp_rw [stateValue_def, witness_stepExpectedReward_quarter hcos]
  have hQ_diff : advantage (pmfKernel witnessTrans) witnessReward (1 / 2)
      (witnessPolicy witnessInitIterate.theta) 0 0 -
      advantage (pmfKernel witnessTrans) witnessReward (1 / 2)
        (witnessPolicy witnessInitIterate.theta) 0 1 = 1 := by
    simp only [advantage_def, actionValue_def, witnessReward, pmfKernel_apply, witnessTrans,
      ite_true, ite_false, one_ne_zero, integral_pmf_toMeasure, Fin.sum_univ_two,
      PMF.pure_apply, Fin.isValue, smul_eq_mul]
    rw [hV_eq]; simp
  have hprob_vis : IsProbabilityMeasure
      (visitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy witnessInitIterate.theta)) :=
    isProbabilityMeasure_visitationMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy witnessInitIterate.theta)
      (witnessPolicy_measurable _)
  have hprob_sv : IsProbabilityMeasure
      (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy witnessInitIterate.theta)) :=
    isProbabilityMeasure_stateVisitationMeasure (pmfKernel witnessTrans) (by norm_num)
      (by norm_num) witnessInit.toMeasure (witnessPolicy witnessInitIterate.theta)
      (witnessPolicy_measurable _)
  have hadv_bd := abs_advantage_le (R := 1) (γ := 1 / 2) (pmfKernel witnessTrans)
    (by norm_num) (by norm_num) (fun s a ↦ witness_joint_assumptions_satisfied.1 s a |>.1)
    (fun s a ↦ witness_joint_assumptions_satisfied.1 s a |>.2)
    witnessReward_measurable (witnessPolicy witnessInitIterate.theta) (witnessPolicy_measurable _)
  have hscore_bd := witness_joint_assumptions_satisfied.2.2.1 witnessInitIterate.theta
  have hf_bd : ∀ p : Fin 2 × Fin 4,
      ‖advantage (pmfKernel witnessTrans) witnessReward (1 / 2)
        (witnessPolicy witnessInitIterate.theta) p.1 p.2 •
          witnessScore witnessInitIterate.theta p.1 p.2‖ ≤ 2 := fun p ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := hadv_bd p.1 p.2
    norm_num at h1
    exact (mul_le_mul h1 (hscore_bd p.1 p.2) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hcoord : WithLp.ofLp (mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
      witnessInit.toMeasure (witnessPolicy witnessInitIterate.theta)
      (witnessScore witnessInitIterate.theta)) 0 ≤ -(1 / 16 : ℝ) := by
    rw [mdpPolicyGrad_def, policyGradFromVisitation_def,
      integral_visitationMeasure_eq_state (pmfKernel witnessTrans) (by norm_num) (by norm_num)
        witnessInit.toMeasure (witnessPolicy witnessInitIterate.theta)
        (witnessPolicy_measurable _) (Measurable.of_discrete).stronglyMeasurable hf_bd,
      integral_fintype .of_finite]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_four,
      witnessScore, witnessPolicy_toReal, witnessInitIterate, trigProb, trigDeriv,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    dsimp only [witnessInitIterate] at hQ_diff hsv0
    norm_num
    nlinarith
  have hle := PiLp.norm_apply_le (mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
    witnessInit.toMeasure (witnessPolicy witnessInitIterate.theta)
    (witnessScore witnessInitIterate.theta)) 0
  rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at hle
  nlinarith

/-- Non-vacuity theorem: the concrete trigonometric MDP witness `pmfKernel witnessTrans,
witnessReward, witnessInit.toMeasure, witnessPolicy, witnessScore` and non-degenerate iterate
`witnessInitIterate` satisfy every hypothesis of `fednpg_admm_mdp_stationary_convergence` and
`fednpg_admm_mdp_onestep_comm_complexity`, yielding a non-vacuous `eps = 1 / 1000 < ‖∇ J(θ^0)‖^2`
stationary-point trajectory with strictly reduced per-agent communication (`d = 2`). -/
theorem witness_fednpg_admm_convergence_nonvacuous :
    let γ : ℝ := 1 / 2; let R : ℝ := 1; let G : ℝ := 1; let M : ℝ := 4; let μF : ℝ := 1 / 48
    let eps : ℝ := 1 / 1000
    let η := mdpAdmmStepsize M G R γ μF
    let wStar := fun θ ↦ mdpExactNpgDir (pmfKernel witnessTrans) witnessReward γ
      witnessInit.toMeasure (witnessPolicy θ) (witnessScore θ)
    let grad := fun θ ↦ mdpPolicyGrad (pmfKernel witnessTrans) witnessReward γ
      witnessInit.toMeasure (witnessPolicy θ) (witnessScore θ)
    let K := max 1 (Nat.ceil (fedNpgAdmmIterConst M G R γ μF
      (admmInitError G witnessInitIterate (wStar witnessInitIterate.theta)) / eps))
    let Hseq : ℕ → Fin 2 → Mat 2 := fun k _ ↦ fisherMatrix (visitationMeasure
      (pmfKernel witnessTrans) γ witnessInit.toMeasure
      (witnessPolicy (witnessOracleIterate η k).theta))
      (witnessScore (witnessOracleIterate η k).theta)
    let gseq : ℕ → Fin 2 → Euc 2 := fun k _ ↦ grad (witnessOracleIterate η k).theta
    let st := fedNpgAdmmConstRun Hseq gseq (G ^ 2) η witnessInitIterate
    eps < ‖grad witnessInitIterate.theta‖ ^ 2 ∧
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖grad (st k).theta‖ ^ 2 ≤ eps ∧
      fedNpgAdmmOneStepCommPerAgent K 2 < fedNpgTotalCommPerAgent K 2 := by
  intro γ R G M μF eps η wStar grad K Hseq gseq st
  have hj := witness_joint_assumptions_satisfied
  have hr0 : ∀ s a, 0 ≤ witnessReward s a := fun s a ↦ (hj.1 s a).1
  have hrR : ∀ s a, witnessReward s a ≤ R := fun s a ↦ (hj.1 s a).2
  have hy0 : witnessInitIterate.y = serverUpdate witnessInitIterate.yi := rfl
  have hlam0 : ∑ i : Fin 2, witnessInitIterate.lam i = 0 := by
    rw [Fin.sum_univ_two]; simp [witnessInitIterate]
  have hrun : ∀ k, st k = witnessOracleIterate η k := fun k ↦ by
    induction k with
    | zero => exact fedNpgAdmmConstRun_zero _ _ _ _ _
    | succ k ih =>
      dsimp only [st] at ih ⊢
      rw [fedNpgAdmmConstRun_succ, witnessOracleIterate_succ, ih]
  have hvis : ∀ θ, IsProbabilityMeasure (visitationMeasure (pmfKernel witnessTrans) γ
      witnessInit.toMeasure (witnessPolicy θ)) := fun θ ↦
    isProbabilityMeasure_visitationMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  have hH_psd : ∀ k i, (Hseq k i).PosSemidef := fun k _ ↦ by
    have := hvis (witnessOracleIterate η k).theta
    exact fisherMatrix_posSemidef (integrable_fisherMatrix_entry_of_forall _
      (witnessScore_measurable _) (hj.2.2.1 _))
  have hH_low : ∀ k i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (Hseq k i) v⟫ := fun k _ v ↦ hj.2.2.2.2 _ v
  have hH_high : ∀ k i v, ⟪v, matVec (Hseq k i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2 := fun k _ v ↦ by
    have := hvis (witnessOracleIterate η k).theta
    exact inner_fisherMatrix_le (integrable_fisherMatrix_entry_of_forall _
      (witnessScore_measurable _) (hj.2.2.1 _)) (hj.2.2.1 _) v
  have hstats : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      admmStatError G (Hseq k) (gseq k) (wStar (st k).theta) ≤
      (μF ^ 2 / (15840 * G ^ 8)) * eps := by
    have hzero : ∀ k, admmStatError G (Hseq k) (gseq k) (wStar (st k).theta) = 0 := fun k ↦ by
      rw [hrun k]
      dsimp only [wStar]
      rw [mdpExactNpgDir_def]
      exact admmStatError_eq_zero_of_exact G (witness_fisher_posDef _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp_rw [hzero, Finset.sum_const_zero, mul_zero]; positivity
  set xK : ℝ := fedNpgAdmmIterConst M G R γ μF
    (admmInitError G witnessInitIterate (wStar witnessInitIterate.theta)) / eps
  have hxK0 : 0 ≤ xK := div_nonneg (fedNpgAdmmIterConst_nonneg (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (admmInitError_nonneg _ _ _)) (by norm_num)
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_low : xK ≤ (K : ℝ) := by
    have h1 : xK ≤ (Nat.ceil xK : ℝ) := Nat.le_ceil xK
    have h2 : (Nat.ceil xK : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil xK)
    exact h1.trans h2
  have hK_high : (K : ℝ) ≤ xK + 1 := by
    by_cases hceil : Nat.ceil xK = 0
    · have hK1 : K = 1 := by simp [K, xK, hceil]
      rw [hK1]; push_cast; linarith
    · have hKeq : K = Nat.ceil xK := max_eq_right (Nat.one_le_iff_ne_zero.mpr hceil)
      rw [hKeq]; exact (Nat.ceil_lt_add_one hxK0).le
  have hconv := fednpg_admm_mdp_onestep_comm_complexity (pmfKernel witnessTrans)
    (by norm_num : (1 : ℕ) ≤ 2) (by norm_num) (by norm_num) hr0 hrR witnessReward_measurable
    (by norm_num) (by norm_num) (by norm_num) witnessInit.toMeasure witnessPolicy_measurable
    witnessScore_measurable hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2 witnessInitIterate hy0 hlam0
    (by norm_num : 0 < eps) (by norm_num : 2 ≤ 2) hH_psd hH_low hH_high hK_pos hK_low hK_high
    hstats
  refine ⟨?_, hconv.1, hconv.2.2⟩
  dsimp only [grad, eps]
  linarith [witness_init_grad_norm_sq_ge]

theorem witness_init_sampleGrad_ne :
    samplePolicyGrad (1 / 2)
        (advantage (pmfKernel witnessTrans) witnessReward (1 / 2)
          (witnessPolicy witnessInitIterate.theta) 0 0)
        (witnessScore witnessInitIterate.theta 0 0) ≠
      samplePolicyGrad (1 / 2)
        (advantage (pmfKernel witnessTrans) witnessReward (1 / 2)
          (witnessPolicy witnessInitIterate.theta) 0 2)
        (witnessScore witnessInitIterate.theta 0 2) := by
  have hcos : ∀ s, Real.cos (WithLp.ofLp witnessInitIterate.theta s) = 0 := fun _ ↦ by
    simp [witnessInitIterate, Real.cos_pi_div_two]
  have hV : ∀ s, stateValue (pmfKernel witnessTrans) witnessReward (1 / 2)
      (witnessPolicy witnessInitIterate.theta) s = 1 / 2 := fun s ↦ by
    rw [stateValue_def]
    simp_rw [witness_stepExpectedReward_quarter hcos, ← mul_comm (1 / 4 : ℝ), tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hadv0 : advantage (pmfKernel witnessTrans) witnessReward (1 / 2)
      (witnessPolicy witnessInitIterate.theta) 0 0 = 3 / 4 := by
    simp only [advantage_def, actionValue_def, witnessReward, pmfKernel_apply, witnessTrans,
      ite_true, integral_pmf_toMeasure, Fin.sum_univ_two, PMF.pure_apply, Fin.isValue,
      smul_eq_mul, hV]
    norm_num
  have hs0 : WithLp.ofLp (witnessScore witnessInitIterate.theta 0 0) 0 = -(1 / 2 : ℝ) := by
    simp [witnessScore, witnessInitIterate, trigDeriv, trigProb, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    norm_num
  have hs2 : WithLp.ofLp (witnessScore witnessInitIterate.theta 0 2) 0 = 0 := by
    simp [witnessScore, witnessInitIterate, trigDeriv, trigProb, Real.cos_pi_div_two]
  intro heq
  have h0 := congrArg (fun v : Euc 2 ↦ WithLp.ofLp v 0) heq
  simp only [samplePolicyGrad_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hadv0, hs0, hs2]
    at h0
  norm_num at h0

theorem witness_init_geomSampleGrad_ne :
    ∃ z : GeomAdvSample (Fin 2) (Fin 4),
      samplePolicyGrad (1 / 2)
          (geomAdvantageEst witnessReward (1 / 2) 0 0 z)
          (witnessScore witnessInitIterate.theta 0 0) ≠
        samplePolicyGrad (1 / 2)
          (geomAdvantageEst witnessReward (1 / 2) 0 2 z)
          (witnessScore witnessInitIterate.theta 0 2) := by
  have hcos : ∀ s, Real.cos (WithLp.ofLp witnessInitIterate.theta s) = 0 := fun _ ↦ by
    simp [witnessInitIterate, Real.cos_pi_div_two]
  have hV : ∀ s, stateValue (pmfKernel witnessTrans) witnessReward (1 / 2)
      (witnessPolicy witnessInitIterate.theta) s = 1 / 2 := fun s ↦ by
    rw [stateValue_def]
    simp_rw [witness_stepExpectedReward_quarter hcos, ← mul_comm (1 / 4 : ℝ), tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hadv0 : advantage (pmfKernel witnessTrans) witnessReward (1 / 2)
      (witnessPolicy witnessInitIterate.theta) 0 0 = 3 / 4 := by
    simp only [advantage_def, actionValue_def, witnessReward, pmfKernel_apply, witnessTrans,
      ite_true, integral_pmf_toMeasure, Fin.sum_univ_two, PMF.pure_apply, Fin.isValue,
      smul_eq_mul, hV]
    norm_num
  have hint := integral_geomAdvantageEst (R := 1) (γ := 1 / 2) (pmfKernel witnessTrans)
    (by norm_num) (by norm_num) (fun s a ↦ witness_joint_assumptions_satisfied.1 s a |>.1)
    (fun s a ↦ witness_joint_assumptions_satisfied.1 s a |>.2)
    witnessReward_measurable (witnessPolicy witnessInitIterate.theta)
    (witnessPolicy_measurable _) 0 0
  rw [hadv0] at hint
  have hne : ∃ z : GeomAdvSample (Fin 2) (Fin 4),
      geomAdvantageEst witnessReward (1 / 2) 0 0 z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp_rw [hcon, integral_zero] at hint
    norm_num at hint
  obtain ⟨z, hz⟩ := hne
  refine ⟨z, ?_⟩
  have hs0 : WithLp.ofLp (witnessScore witnessInitIterate.theta 0 0) 0 = -(1 / 2 : ℝ) := by
    simp [witnessScore, witnessInitIterate, trigDeriv, trigProb, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    norm_num
  have hs2 : WithLp.ofLp (witnessScore witnessInitIterate.theta 0 2) 0 = 0 := by
    simp [witnessScore, witnessInitIterate, trigDeriv, trigProb, Real.cos_pi_div_two]
  intro heq
  have h0 := congrArg (fun v : Euc 2 ↦ WithLp.ofLp v 0) heq
  simp only [samplePolicyGrad_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hs0, hs2] at h0
  apply hz
  linarith

end TrigonometricMdpWitness

end Papers.arxiv_2310_19807
