module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolicy
public import PaperLib.Probability.LargeDeviations.EuclideanGartnerEllis
public import Mathlib.Probability.Kernel.Defs

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.ProductMeasure

/-!
# Problem Setup, Stochastic Policy Gradient Iterates, and Noise Assumptions

This module formalizes the problem setup, stochastic softmax policy gradient recursion,
conditional log-moment generating function (LMGF), conditional norm-squared moment generating
function, and standing assumptions of Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on
Policy Gradient Algorithms* (`arXiv:2311.07411v3`), together with row-centering invariants,
conditional expectation identities, continuity properties, and a concrete non-degenerate
Rademacher realization witness on `Fin 2 × Fin 2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_07411.optimalParamSet`, `Papers.arxiv_2311_07411.IsWarmStart`.
- `Papers.arxiv_2311_07411.spgIterate`, `Papers.arxiv_2311_07411.noiseMartingale`,
  `Papers.arxiv_2311_07411.spgHistory`, `Papers.arxiv_2311_07411.spgStepSize`.
- `Papers.arxiv_2311_07411.IsMarkovZeroMeanNoise`, `lintegral_cond_of_theta`,
  `integral_history_cond`, `integral_cond_of_theta`, `integral_history_mul_inner_zero`.
- `Papers.arxiv_2311_07411.condLMGF`, `Papers.arxiv_2311_07411.condNormSqMGF`,
  `Papers.arxiv_2311_07411.IsSubGaussianNoise`, `Papers.arxiv_2311_07411.IsLipschitzCondLMGF`.
- `Papers.arxiv_2311_07411.exists_rademacher_spg_witness_fin_two`.

## Source correspondence

- `mainVDec9.tex`: Section 2 (`\label{ass:init}`, lines 156–213) and
  Section 4 (`\label{ass:CLMGF:reg}`, lines 450–465).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Optimal Softmax Parameter Set and Warm-Start Initialization -/

section OptimalParamSet
variable {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Set $\Theta^\star \subseteq \mathbb{R}^{S \times A}$ of softmax parameters globally minimizing
`mdpRegCostValue` over stationary policies. -/
def optimalParamSet (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) : Set (EuclideanSpace ℝ (S × A)) :=
  {θStar | ∀ π : S → PMF A,
    mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ ≤ mdpRegCostValue P c τ hγ₀ hγ₁ π ρ}
lemma optimalParamSet_def (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) :
    optimalParamSet P c τ hγ₀ hγ₁ ρ = {θStar | ∀ π : S → PMF A,
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ ≤
        mdpRegCostValue P c τ hγ₀ hγ₁ π ρ} := by rfl
@[simp, grind =]
lemma mem_optimalParamSet_iff {P : S → A → PMF S} {c : S → A → ℝ} {γ τ : ℝ}
    {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ρ : PMF S} {θStar : EuclideanSpace ℝ (S × A)} :
    θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ ↔ ∀ π : S → PMF A,
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ ≤
        mdpRegCostValue P c τ hγ₀ hγ₁ π ρ := by rfl

section PosTempOpt
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)

/-- For $\tau > 0$, `softmaxOptLogits` belongs to `optimalParamSet`. -/
theorem softmaxOptLogits_mem_optimalParamSet (ρ : PMF S) :
    softmaxOptLogits P c hγ₀ hγ₁ hτ ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ := by
  rw [mem_optimalParamSet_iff]; exact mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ

/-- Every $\theta^\star \in \Theta^\star$ achieves the same regularized cost as
`softmaxOptLogits`. -/
theorem mdpRegCostValue_eq_of_mem_optimalParamSet {ρ : PMF S} {θStar : EuclideanSpace ℝ (S × A)}
    (hθ : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ) :
    mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ =
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ :=
  le_antisymm (mem_optimalParamSet_iff.mp hθ _)
    (mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ _)

/-- Under full-support $\rho$, $\theta \in \Theta^\star$ iff
`rowCenterLogits θ = softmaxOptLogits`. -/
theorem mem_optimalParamSet_iff_rowCenterLogits_eq {ρ : PMF S} (hρ : ∀ s : S, 0 < (ρ s).toReal)
    (θ : EuclideanSpace ℝ (S × A)) :
    θ ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ ↔
      rowCenterLogits θ = softmaxOptLogits P c hγ₀ hγ₁ hτ := by
  refine ⟨fun hθ ↦ (mdpRegCostValue_eq_min_iff_rowCenterLogits_eq P c hγ₀ hγ₁ hτ hρ θ).mp
    (mdpRegCostValue_eq_of_mem_optimalParamSet P c hγ₀ hγ₁ hτ hθ), fun hrc ↦ ?_⟩
  rw [mem_optimalParamSet_iff]; intro π; rw [← softmaxPolicy_rowCenterLogits θ, hrc]
  exact mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ π

/-- Under full-support $\rho$, every $\theta^\star \in \Theta^\star$ induces the same policy as
`softmaxOptLogits`. -/
theorem softmaxPolicy_eq_of_mem_optimalParamSet {ρ : PMF S} (hρ : ∀ s : S, 0 < (ρ s).toReal)
    {θStar : EuclideanSpace ℝ (S × A)} (hθ : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ) :
    softmaxPolicy θStar = softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) := by
  rw [← softmaxPolicy_rowCenterLogits θStar,
    (mem_optimalParamSet_iff_rowCenterLogits_eq P c hγ₀ hγ₁ hτ hρ θStar).mp hθ]

/-- Distance to $\Theta^\star$ equals the row-centered residual norm to `softmaxOptLogits`. -/
theorem exists_mem_optimalParamSet_norm_sub_le_iff {ρ : PMF S} (hρ : ∀ s : S, 0 < (ρ s).toReal)
    (θ : EuclideanSpace ℝ (S × A)) (Δ : ℝ) :
    (∃ θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ, ‖θ - θStar‖ ≤ Δ) ↔
      ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ≤ Δ := by
  constructor
  · rintro ⟨θStar, hθStar, hle⟩
    have hrc := (mem_optimalParamSet_iff_rowCenterLogits_eq P c hγ₀ hγ₁ hτ hρ θStar).mp hθStar
    exact (by rw [← hrc, ← map_sub]; exact norm_rowCenterLogits_le (θ - θStar) :
      ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ≤ ‖θ - θStar‖).trans hle
  · intro hle
    refine ⟨softmaxOptLogits P c hγ₀ hγ₁ hτ + (θ - rowCenterLogits θ), ?_, ?_⟩
    · rw [mem_optimalParamSet_iff_rowCenterLogits_eq P c hγ₀ hγ₁ hτ hρ, map_add, map_sub,
        rowCenterLogits_softmaxOptLogits, rowCenterLogits_idem, sub_self, add_zero]
    · rwa [show θ - (softmaxOptLogits P c hγ₀ hγ₁ hτ + (θ - rowCenterLogits θ)) =
        rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ by abel]

end PosTempOpt

/-- Warm-start and sufficient-exploration condition: $\rho(s) > 0$ for all $s$, $\Delta > 0$, and
there exists $\theta^\star \in \Theta^\star$ within distance $\Delta$ of $\theta_1(\omega)$ for
all $\omega$. -/
def IsWarmStart (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (Δ : ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) : Prop :=
  (∀ s : S, 0 < (ρ s).toReal) ∧ 0 < Δ ∧
    ∃ θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ, ∀ ω : Ω, ‖θ₁ ω - θStar‖ ≤ Δ
lemma isWarmStart_def (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (Δ : ℝ) (θ₁ : Ω → EuclideanSpace ℝ (S × A)) :
    IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁ = ((∀ s : S, 0 < (ρ s).toReal) ∧ 0 < Δ ∧
      ∃ θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ, ∀ ω : Ω, ‖θ₁ ω - θStar‖ ≤ Δ) := by rfl

section WarmStartAPI
variable {P : S → A → PMF S} {c : S → A → ℝ} {γ τ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
  {ρ : PMF S} {Δ : ℝ} {θ₁ : Ω → EuclideanSpace ℝ (S × A)}

@[simp, grind =]
lemma isWarmStart_iff :
    IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁ ↔ (∀ s : S, 0 < (ρ s).toReal) ∧ 0 < Δ ∧
      ∃ θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ, ∀ ω : Ω, ‖θ₁ ω - θStar‖ ≤ Δ := by rfl
lemma IsWarmStart.pos_rho (h : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁) (s : S) : 0 < (ρ s).toReal :=
  by exact h.1 s
lemma IsWarmStart.pos_delta (h : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁) : 0 < Δ := by exact h.2.1
lemma IsWarmStart.exists_optimalParam (h : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁) :
    ∃ θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ, ∀ ω : Ω, ‖θ₁ ω - θStar‖ ≤ Δ := by exact h.2.2

/-- Row-centered distance bound on $\theta_1(\omega)$ under `IsWarmStart` and $\tau > 0$. -/
theorem IsWarmStart.norm_rowCenterLogits_sub_le (h : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    (hτ : 0 < τ) (ω : Ω) :
    ‖rowCenterLogits (θ₁ ω) - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ≤ Δ := by
  rcases h.exists_optimalParam with ⟨θStar, hθStar, hle⟩
  exact (exists_mem_optimalParamSet_norm_sub_le_iff P c hγ₀ hγ₁ hτ h.pos_rho (θ₁ ω) Δ).mp
    ⟨θStar, hθStar, hle ω⟩

end WarmStartAPI
end OptimalParamSet

/-! ### 2. Stochastic Policy Gradient Iterates, Row-Centering, and History Factorization -/

section SPGProcess

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    rw [funext fun x ↦ Finset.sum_cons ha]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_of_fixedPoint_contraction {Θ V : Type*} [TopologicalSpace Θ]
    [NormedAddCommGroup V] {γ : ℝ} (hγ₁ : γ < 1) {F : Θ → V → V} {xFn : Θ → V}
    (hfix : ∀ θ, F θ (xFn θ) = xFn θ) (hcon : ∀ θ x y, ‖F θ x - F θ y‖ ≤ γ * ‖x - y‖)
    (hcont : ∀ y, Continuous (fun θ ↦ F θ y)) : Continuous xFn := by
  rw [continuous_iff_continuousAt]; intro θ₂
  let err : Θ → ℝ := fun θ₁ ↦ (1 - γ)⁻¹ * ‖F θ₁ (xFn θ₂) - F θ₂ (xFn θ₂)‖
  have herr : Continuous err :=
    continuous_const.mul (continuous_norm.comp ((hcont (xFn θ₂)).sub continuous_const))
  have hbound : ∀ θ₁ : Θ, ‖xFn θ₁ - xFn θ₂‖ ≤ err θ₁ := fun θ₁ ↦ by
    have htri : ‖xFn θ₁ - xFn θ₂‖ ≤
        ‖F θ₁ (xFn θ₁) - F θ₁ (xFn θ₂)‖ + ‖F θ₁ (xFn θ₂) - F θ₂ (xFn θ₂)‖ := by
      conv_lhs => rw [← hfix θ₁, ← hfix θ₂]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hc := hcon θ₁ (xFn θ₁) (xFn θ₂)
    dsimp only [err]; rw [← div_eq_inv_mul, le_div_iff₀' (sub_pos.mpr hγ₁)]; linarith
  have h0 : err θ₂ = 0 := by simp [err]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound (h0 ▸ herr.continuousAt)

private lemma continuous_toReal_softmaxPolicy {S A : Type*} [Fintype A] [Nonempty A]
    (s : S) (a : A) :
    Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦ (softmaxPolicy θ s a).toReal) := by
  rw [funext fun θ ↦ toReal_softmaxPolicy_eq_exp_div_sum θ s a]
  exact (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ (s, a))).div
    (continuous_sum Finset.univ fun b _ ↦
      Real.continuous_exp.comp (PiLp.continuous_apply 2 _ (s, b)))
    fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma continuous_softmaxRegGrad_basic {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) : Continuous (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) := by
  let μ₀ : S → ℝ := fun s' ↦ (ρ s').toReal
  have hocc_lp : Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦
      WithLp.toLp 1 (stateOccupancy P hγ₀ hγ₁ μ₀ (softmaxPolicy θ))) := by
    refine continuous_of_fixedPoint_contraction hγ₁
      (F := fun θ x ↦ occupancyAdjointLp P γ μ₀ (softmaxPolicy θ) x)
      (fun θ ↦ PiLp.ext fun s ↦ by
        simpa [ofLp_occupancyAdjointLp] using
          congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ μ₀ (softmaxPolicy θ)) s)
      (fun θ x y ↦ ?_) (fun y ↦ ?_)
    · have hlip :=
        (contractingWith_occupancyAdjointLp P hγ₀ hγ₁ μ₀ (softmaxPolicy θ)).2.dist_le_mul x y
      simpa [dist_eq_norm] using hlip.trans_eq (congrArg (· * ‖x - y‖) (NNReal.coe_mk γ hγ₀))
    · refine (PiLp.continuous_toLp 1 _).comp (continuous_pi fun s' ↦ ?_)
      simp_rw [ofLp_occupancyAdjointLp, occupancyAdjointOp_apply]
      refine continuous_const.add (continuous_const.mul (continuous_sum Finset.univ fun s _ ↦
        continuous_sum Finset.univ fun a _ ↦ ?_))
      exact (continuous_const.mul (continuous_toReal_softmaxPolicy s a)).mul continuous_const
  have hent : ∀ s' : S,
      Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦ mdpStateEntropy (softmaxPolicy θ) s') := by
    intro s'; rw [funext fun θ ↦ mdpStateEntropy_def (softmaxPolicy θ) s']
    exact continuous_sum Finset.univ fun a _ ↦
      Real.continuous_negMulLog.comp (continuous_toReal_softmaxPolicy s' a)
  have hcost : Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦
      mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ)) := by
    let rFn : EuclideanSpace ℝ (S × A) → S → A → ℝ :=
      fun θ s' a ↦ c s' a - τ * mdpStateEntropy (softmaxPolicy θ) s'
    refine continuous_of_fixedPoint_contraction hγ₁
      (F := fun θ v ↦ randPolicyBellmanOp P (rFn θ) γ (softmaxPolicy θ) v)
      (fun θ ↦ by
        rw [mdpRegCostVec_def]; exact randPolicyBellmanOp_randPolicyValue P _ hγ₀ hγ₁ _)
      (fun θ ↦ norm_randPolicyBellmanOp_sub_le P (rFn θ) hγ₀ (softmaxPolicy θ)) (fun v ↦ ?_)
    refine continuous_pi fun s ↦ ?_
    simp_rw [randPolicyBellmanOp_apply, bellmanActionVal_def, rFn]
    refine continuous_sum Finset.univ fun a _ ↦ (continuous_toReal_softmaxPolicy s a).mul ?_
    exact (continuous_const.sub (continuous_const.mul (hent s))).add continuous_const
  have hv_coord : ∀ s : S, Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦
      mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s) := fun s ↦ (continuous_apply s).comp hcost
  have hadv : ∀ s : S, ∀ a : A, Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦
      mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a) := fun s a ↦ by
    simp_rw [mdpRegAdvantage_def, mdpRegActionCost_def, bellmanActionVal_def]
    refine ((continuous_const.add (continuous_const.mul (continuous_sum Finset.univ fun s' _ ↦
      continuous_const.mul (hv_coord s')))).add (continuous_const.mul ?_)).sub (hv_coord s)
    exact (continuous_toReal_softmaxPolicy s a).log fun θ ↦ (softmaxPolicy_pos θ s a).ne'
  have hfn : softmaxRegGrad P c τ hγ₀ hγ₁ ρ = fun θ ↦ WithLp.toLp 2 fun sa : S × A ↦
      stateOccupancy P hγ₀ hγ₁ μ₀ (softmaxPolicy θ) sa.1 * (softmaxPolicy θ sa.1 sa.2).toReal *
        mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) sa.1 sa.2 :=
    funext fun θ ↦ PiLp.ext fun sa ↦ softmaxRegGrad_apply_eq_stateOccupancy P c τ hγ₀ hγ₁ ρ θ sa
  rw [hfn]; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun sa ↦ ?_)
  exact (((PiLp.continuous_apply 1 _ sa.1).comp hocc_lp).mul
    (continuous_toReal_softmaxPolicy sa.1 sa.2)).mul (hadv sa.1 sa.2)

section Iterates
variable {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
  (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (ηSeq : ℕ → ℝ)
  (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))

/-- Stochastic policy gradient parameter sequence $(\theta_{n+1})_{n \ge 0}$ started at $\theta_1$
with step sizes `ηSeq` and estimation noise $Z_n = g(\theta_n) - \tilde g(\theta_n)$. -/
def spgIterate : ℕ → Ω → EuclideanSpace ℝ (S × A)
  | 0 => θ₁
  | n + 1 => fun ω ↦ spgIterate n ω -
      (ηSeq n) • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (spgIterate n ω) + (ηSeq n) • Z n ω
@[simp, grind =]
lemma spgIterate_zero : spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z 0 = θ₁ := by rfl
lemma spgIterate_succ_def (n : ℕ) :
    spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z (n + 1) = fun ω ↦
      spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω -
        (ηSeq n) • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω) +
        (ηSeq n) • Z n ω := by rfl
@[simp, grind =]
lemma spgIterate_succ (n : ℕ) (ω : Ω) :
    spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z (n + 1) ω =
      spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω -
        (ηSeq n) • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω) +
        (ηSeq n) • Z n ω := by rfl

end Iterates

/-- History tuple $(\theta_1(\omega), (Z_0(\omega), \dots, Z_{n-1}(\omega)))$ prior to $Z_n$. -/
def spgHistory {Ω E : Type*} (θ₁ : Ω → E) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E × (Fin n → E) :=
  (θ₁ ω, fun (i : Fin n) ↦ Z i.1 ω)
lemma spgHistory_def {Ω E : Type*} (θ₁ : Ω → E) (Z : ℕ → Ω → E) (n : ℕ) :
    spgHistory θ₁ Z n = fun ω ↦ (θ₁ ω, fun (i : Fin n) ↦ Z i.1 ω) := by rfl
@[simp, grind =]
lemma spgHistory_apply {Ω E : Type*} (θ₁ : Ω → E) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    spgHistory θ₁ Z n ω = (θ₁ ω, fun (i : Fin n) ↦ Z i.1 ω) := by rfl

/-- Measurability of `spgHistory` from measurability of $\theta_1$ and $(Z_k)_{k \ge 0}$. -/
theorem measurable_spgHistory {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {θ₁ : Ω → E} {Z : ℕ → Ω → E} (hθ₁ : Measurable θ₁) (hZ : ∀ n : ℕ, Measurable (Z n))
    (n : ℕ) : Measurable (spgHistory θ₁ Z n) :=
  hθ₁.prodMk (measurable_pi_iff.mpr fun (i : Fin n) ↦ hZ i.1)

section HistoryFactorization
variable {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
  (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (ηSeq : ℕ → ℝ)

private def spgHistoryFn : (n : ℕ) →
    (EuclideanSpace ℝ (S × A) × (Fin n → EuclideanSpace ℝ (S × A))) → EuclideanSpace ℝ (S × A)
  | 0, h => h.1
  | n + 1, h =>
      let θn := spgHistoryFn n (h.1, fun i ↦ h.2 i.castSucc)
      θn - (ηSeq n) • softmaxRegGrad P c τ hγ₀ hγ₁ ρ θn + (ηSeq n) • h.2 (Fin.last n)

private lemma continuous_spgHistoryFn (n : ℕ) :
    Continuous (spgHistoryFn P c τ hγ₀ hγ₁ ρ ηSeq n) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    have hsnd : Continuous (Prod.snd : EuclideanSpace ℝ (S × A) ×
        (Fin (n + 1) → EuclideanSpace ℝ (S × A)) → (Fin (n + 1) → EuclideanSpace ℝ (S × A))) :=
      continuous_snd
    have hpre := ih.comp (continuous_fst.prodMk
      (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp hsnd))
    exact (hpre.sub (((continuous_softmaxRegGrad_basic P c τ hγ₀ hγ₁ ρ).comp hpre).const_smul
      (ηSeq n))).add (((continuous_apply (Fin.last n)).comp hsnd).const_smul (ηSeq n))

private lemma spgIterate_eq_spgHistoryFn (θ₁ : Ω → EuclideanSpace ℝ (S × A))
    (Z : ℕ → Ω → EuclideanSpace ℝ (S × A)) (n : ℕ) (ω : Ω) :
    spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω =
      spgHistoryFn P c τ hγ₀ hγ₁ ρ ηSeq n (spgHistory θ₁ Z n ω) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spgHistoryFn, spgHistory_apply, ih]

/-- `spgIterate` factors through `spgHistory` via a measurable function. -/
theorem exists_measurable_spgIterate_eq_spgHistory (θ₁ : Ω → EuclideanSpace ℝ (S × A))
    (Z : ℕ → Ω → EuclideanSpace ℝ (S × A)) (n : ℕ) :
    ∃ fn : (EuclideanSpace ℝ (S × A) × (Fin n → EuclideanSpace ℝ (S × A))) →
        EuclideanSpace ℝ (S × A),
      Measurable fn ∧
        ∀ ω : Ω, spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω = fn (spgHistory θ₁ Z n ω) :=
  ⟨spgHistoryFn P c τ hγ₀ hγ₁ ρ ηSeq n,
    (continuous_spgHistoryFn P c τ hγ₀ hγ₁ ρ ηSeq n).measurable,
    spgIterate_eq_spgHistoryFn P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n⟩

/-- Measurability of `spgIterate` whenever $\theta_1$ and all $Z_k$ are measurable. -/
theorem measurable_spgIterate [MeasurableSpace Ω] {θ₁ : Ω → EuclideanSpace ℝ (S × A)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)} (hθ₁ : Measurable θ₁)
    (hZ : ∀ n : ℕ, Measurable (Z n)) (n : ℕ) :
    Measurable (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n) := by
  rw [funext (spgIterate_eq_spgHistoryFn P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n)]
  exact (continuous_spgHistoryFn P c τ hγ₀ hγ₁ ρ ηSeq n).measurable.comp
    (measurable_spgHistory hθ₁ hZ n)

end HistoryFactorization

/-- Cumulative weighted noise sum $M_n(\omega) = \sum_{k=0}^{n-1} \eta_k Z_k(\omega)$. -/
def noiseMartingale {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ηSeq : ℕ → ℝ) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  ∑ k ∈ Finset.range n, (ηSeq k) • Z k ω
lemma noiseMartingale_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ηSeq : ℕ → ℝ) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    noiseMartingale ηSeq Z n ω = ∑ k ∈ Finset.range n, (ηSeq k) • Z k ω := by rfl
@[simp, grind =]
lemma noiseMartingale_zero {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ηSeq : ℕ → ℝ) (Z : ℕ → Ω → E) (ω : Ω) : noiseMartingale ηSeq Z 0 ω = 0 := by
  simp [noiseMartingale]
@[simp, grind =]
lemma noiseMartingale_succ {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ηSeq : ℕ → ℝ) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    noiseMartingale ηSeq Z (n + 1) ω = noiseMartingale ηSeq Z n ω + (ηSeq n) • Z n ω := by
  rw [noiseMartingale_def, Finset.sum_range_succ, ← noiseMartingale_def]

section RowCenterConservation
variable {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → PMF S) (c : S → A → ℝ) {γ : ℝ} (τ : ℝ)
  (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (ηSeq : ℕ → ℝ)
  (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))

/-- Row-sum conservation modulo noise: for each state $s$, the action-sum of `spgIterate` equals
the initial action-sum plus the action-sum of `noiseMartingale`. -/
theorem sum_spgIterate_eq_sum_init_add_noiseMartingale (n : ℕ) (ω : Ω) (s : S) :
    ∑ a : A, spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω (s, a) =
      ∑ a : A, θ₁ ω (s, a) + ∑ a : A, noiseMartingale ηSeq Z n ω (s, a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ a : A, spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z (n + 1) ω (s, a) =
        spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω (s, a) - ηSeq n * softmaxRegGrad P c τ hγ₀ hγ₁ ρ
          (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω) (s, a) + ηSeq n * Z n ω (s, a) := fun _ ↦ rfl
    have hmart : ∀ a : A, noiseMartingale ηSeq Z (n + 1) ω (s, a) =
        noiseMartingale ηSeq Z n ω (s, a) + ηSeq n * Z n ω (s, a) := fun a ↦ by
      rw [noiseMartingale_succ]; rfl
    simp_rw [hstep, hmart, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_softmaxRegGrad_eq_zero, mul_zero, sub_zero, ih, add_assoc]

/-- Autonomous recursion on the row-centered subspace for `rowCenterLogits (spgIterate ...)`. -/
theorem rowCenterLogits_spgIterate_succ (n : ℕ) (ω : Ω) :
    rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z (n + 1) ω) =
      rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω) -
        (ηSeq n) • softmaxRegGrad P c τ hγ₀ hγ₁ ρ
          (rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)) +
        (ηSeq n) • rowCenterLogits (Z n ω) := by
  rw [spgIterate_succ, map_add, map_sub, map_smul, map_smul, rowCenterLogits_softmaxRegGrad,
    softmaxRegGrad_rowCenterLogits]

end RowCenterConservation

/-- Decaying step-size schedule $\eta_{n+1} = \eta / ((n + 1) + t_0 + 1)$ for iterate $t = n + 1$.
-/
def spgStepSize (η t₀ : ℝ) (n : ℕ) : ℝ := η / ((n : ℝ) + 1 + t₀ + 1)
lemma spgStepSize_def (η t₀ : ℝ) :
    spgStepSize η t₀ = fun n : ℕ ↦ η / ((n : ℝ) + 1 + t₀ + 1) := by rfl
@[simp, grind =]
lemma spgStepSize_apply (η t₀ : ℝ) (n : ℕ) :
    spgStepSize η t₀ n = η / ((n : ℝ) + 1 + t₀ + 1) := by rfl
lemma spgStepSize_pos {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (n : ℕ) : 0 < spgStepSize η t₀ n :=
  by rw [spgStepSize_apply]; exact div_pos hη (by positivity)

end SPGProcess

/-! ### 3. Markov Conditional Zero-Mean Noise and Tower Integration Identities -/

section MarkovNoise
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Time-homogeneous Markov conditional law and zero-mean condition for $(Z_n)_{n \ge 0}$
relative to $(\theta_n)_{n \ge 0}$ and Markov kernel $\kappa$. -/
def IsMarkovZeroMeanNoise (μ : Measure Ω)
    (θSeq : ℕ → Ω → EuclideanSpace ℝ ι) (θ₁ : Ω → EuclideanSpace ℝ ι)
    (Z : ℕ → Ω → EuclideanSpace ℝ ι)
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) : Prop :=
  IsMarkovKernel κ ∧ Measurable θ₁ ∧ (∀ n : ℕ, Measurable (Z n)) ∧
    (∀ (n : ℕ)
      (φ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ≥0∞),
      Measurable φ → ∫⁻ ω, φ (spgHistory θ₁ Z n ω, Z n ω) ∂μ =
        ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z) ∂(κ (θSeq n ω))) ∂μ) ∧
    (∀ θ : EuclideanSpace ℝ ι, Integrable id (κ θ) ∧ ∫ z, z ∂(κ θ) = 0)
lemma isMarkovZeroMeanNoise_def (μ : Measure Ω)
    (θSeq : ℕ → Ω → EuclideanSpace ℝ ι) (θ₁ : Ω → EuclideanSpace ℝ ι)
    (Z : ℕ → Ω → EuclideanSpace ℝ ι) (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) :
    IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ =
      (IsMarkovKernel κ ∧ Measurable θ₁ ∧ (∀ n : ℕ, Measurable (Z n)) ∧
        (∀ (n : ℕ)
          (φ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ≥0∞),
          Measurable φ → ∫⁻ ω, φ (spgHistory θ₁ Z n ω, Z n ω) ∂μ =
            ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z) ∂(κ (θSeq n ω))) ∂μ) ∧
        (∀ θ : EuclideanSpace ℝ ι, Integrable id (κ θ) ∧ ∫ z, z ∂(κ θ) = 0)) := by rfl

section NoiseAPI
variable {μ : Measure Ω} {θSeq : ℕ → Ω → EuclideanSpace ℝ ι} {θ₁ : Ω → EuclideanSpace ℝ ι}
  {Z : ℕ → Ω → EuclideanSpace ℝ ι} {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)}

@[simp, grind =]
lemma isMarkovZeroMeanNoise_iff :
    IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ ↔
      IsMarkovKernel κ ∧ Measurable θ₁ ∧ (∀ n : ℕ, Measurable (Z n)) ∧
        (∀ (n : ℕ)
          (φ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ≥0∞),
          Measurable φ → ∫⁻ ω, φ (spgHistory θ₁ Z n ω, Z n ω) ∂μ =
            ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z) ∂(κ (θSeq n ω))) ∂μ) ∧
        (∀ θ : EuclideanSpace ℝ ι, Integrable id (κ θ) ∧ ∫ z, z ∂(κ θ) = 0) := by rfl
lemma IsMarkovZeroMeanNoise.isMarkovKernel (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) :
    IsMarkovKernel κ := by exact h.1
lemma IsMarkovZeroMeanNoise.measurable_init (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) :
    Measurable θ₁ := by exact h.2.1
lemma IsMarkovZeroMeanNoise.measurable_noise (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) (n : ℕ) :
    Measurable (Z n) := by exact h.2.2.1 n
lemma IsMarkovZeroMeanNoise.lintegral_history_cond (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ)
    (n : ℕ)
    {φ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ω, φ (spgHistory θ₁ Z n ω, Z n ω) ∂μ =
      ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z) ∂(κ (θSeq n ω))) ∂μ := by exact h.2.2.2.1 n φ hφ
lemma IsMarkovZeroMeanNoise.integrable_id (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ)
    (θ : EuclideanSpace ℝ ι) : Integrable id (κ θ) := by exact (h.2.2.2.2 θ).1
lemma IsMarkovZeroMeanNoise.integral_eq_zero (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ)
    (θ : EuclideanSpace ℝ ι) : ∫ z, z ∂(κ θ) = 0 := by exact (h.2.2.2.2 θ).2

/-- Nonnegative conditional expectation identity for $g(\theta_n, Z_n)$ when $\theta_n$ factors
measurably through `spgHistory θ₁ Z n`. -/
theorem lintegral_cond_of_theta (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) {n : ℕ}
    (hfactor : ∃ fn : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) → EuclideanSpace ℝ ι,
      Measurable fn ∧ ∀ ω : Ω, θSeq n ω = fn (spgHistory θ₁ Z n ω))
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (θSeq n ω, Z n ω) ∂μ = ∫⁻ ω, (∫⁻ z, g (θSeq n ω, z) ∂(κ (θSeq n ω))) ∂μ := by
  rcases hfactor with ⟨fn, hfn, heq⟩
  have hcomp : Measurable
      (fun p : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι ↦
        g (fn p.1, p.2)) := hg.comp ((hfn.comp measurable_fst).prodMk measurable_snd)
  have hl := h.lintegral_history_cond n hcomp; simp_rw [← heq] at hl; exact hl

/-- Integrability criterion for history-and-noise observables via $\kappa$. -/
theorem integrable_history_of_cond (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) {n : ℕ}
    {φ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ}
    (hφ : Measurable φ)
    (hfin : ∫⁻ ω, (∫⁻ z, ‖φ (spgHistory θ₁ Z n ω, z)‖ₑ ∂(κ (θSeq n ω))) ∂μ < ⊤) :
    Integrable (fun ω ↦ φ (spgHistory θ₁ Z n ω, Z n ω)) μ :=
  ⟨(hφ.comp ((measurable_spgHistory h.measurable_init h.measurable_noise n).prodMk
    (h.measurable_noise n))).aestronglyMeasurable, by
      rwa [HasFiniteIntegral, h.lintegral_history_cond n hφ.eNorm]⟩

private lemma lintegral_ofReal_cond_aux (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) {n : ℕ}
    (hθn : Measurable (θSeq n))
    {ψ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ}
    (hψ : Measurable ψ) (hint : Integrable (fun ω ↦ ψ (spgHistory θ₁ Z n ω, Z n ω)) μ) :
    let F : Ω → ℝ≥0∞ := fun ω ↦
      ∫⁻ z, ENNReal.ofReal (ψ (spgHistory θ₁ Z n ω, z)) ∂(κ (θSeq n ω))
    Measurable F ∧ (∫⁻ ω, ENNReal.ofReal (ψ (spgHistory θ₁ Z n ω, Z n ω)) ∂μ = ∫⁻ ω, F ω ∂μ) ∧
      (∫⁻ ω, F ω ∂μ ≠ ⊤) ∧ (∀ᵐ ω ∂μ, F ω < ⊤) := by
  have _ := h.isMarkovKernel
  have hH := measurable_spgHistory h.measurable_init h.measurable_noise n
  have hmψ : Measurable (fun p ↦ ENNReal.ofReal (ψ p)) := ENNReal.measurable_ofReal.comp hψ
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z, ENNReal.ofReal (ψ (spgHistory θ₁ Z n ω, z)) ∂(κ (θSeq n ω))
  have hmF : Measurable F := by
    simpa [F] using (hmψ.comp ((hH.comp measurable_fst).prodMk measurable_snd))
      |>.lintegral_kernel_prod_right' (κ := κ.comap (θSeq n) hθn)
  have hl := h.lintegral_history_cond n hmψ
  have hfin : ∫⁻ ω, F ω ∂μ ≠ ⊤ := by
    rw [← hl]; refine ((lintegral_mono fun ω ↦ ?_).trans_lt hint.hasFiniteIntegral).ne
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact ⟨hmF, hl, hfin, ae_lt_top hmF hfin⟩

/-- Bochner tower property for measurable real-valued functions of `(spgHistory θ₁ Z n ω, Z n ω)`.
-/
theorem integral_history_cond (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) {n : ℕ}
    (hθn : Measurable (θSeq n))
    {φ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ}
    (hφ : Measurable φ) (hint : Integrable (fun ω ↦ φ (spgHistory θ₁ Z n ω, Z n ω)) μ) :
    ∫ ω, φ (spgHistory θ₁ Z n ω, Z n ω) ∂μ =
      ∫ ω, (∫ z, φ (spgHistory θ₁ Z n ω, z) ∂(κ (θSeq n ω))) ∂μ := by
  obtain ⟨hmFPos, hlPos, hfinPos, haePos⟩ := lintegral_ofReal_cond_aux h hθn hφ hint
  obtain ⟨hmFNeg, hlNeg, hfinNeg, haeNeg⟩ := lintegral_ofReal_cond_aux h hθn hφ.neg hint.neg
  simp only [Pi.neg_apply] at hmFNeg hlNeg hfinNeg haeNeg
  let FPos : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z, ENNReal.ofReal (φ (spgHistory θ₁ Z n ω, z)) ∂(κ (θSeq n ω))
  let FNeg : Ω → ℝ≥0∞ :=
    fun ω ↦ ∫⁻ z, ENNReal.ofReal (-φ (spgHistory θ₁ Z n ω, z)) ∂(κ (θSeq n ω))
  have hae_eq : ∀ᵐ ω ∂μ,
      ∫ z, φ (spgHistory θ₁ Z n ω, z) ∂(κ (θSeq n ω)) = (FPos ω).toReal - (FNeg ω).toReal := by
    filter_upwards [haePos, haeNeg] with ω hωPos hωNeg
    have hm_z : Measurable (fun z ↦ φ (spgHistory θ₁ Z n ω, z)) :=
      hφ.comp (measurable_const.prodMk measurable_id)
    have hsplit : ∀ z : EuclideanSpace ℝ ι, ‖φ (spgHistory θ₁ Z n ω, z)‖ₑ =
        ENNReal.ofReal (φ (spgHistory θ₁ Z n ω, z)) +
          ENNReal.ofReal (-φ (spgHistory θ₁ Z n ω, z)) := fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total 0 (φ (spgHistory θ₁ Z n ω, z)) with h0 | h0
      · rw [abs_of_nonneg h0, show ENNReal.ofReal (-φ (spgHistory θ₁ Z n ω, z)) = 0 from
          ENNReal.ofReal_eq_zero.mpr (by linarith), add_zero]
      · rw [abs_of_nonpos h0, show ENNReal.ofReal (φ (spgHistory θ₁ Z n ω, z)) = 0 from
          ENNReal.ofReal_eq_zero.mpr h0, zero_add]
    have hint_z : Integrable (fun z ↦ φ (spgHistory θ₁ Z n ω, z)) (κ (θSeq n ω)) := by
      refine ⟨hm_z.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]; simp_rw [hsplit]
      rw [lintegral_add_left (f := fun z ↦ ENNReal.ofReal (φ (spgHistory θ₁ Z n ω, z)))
        (ENNReal.measurable_ofReal.comp hm_z)]
      exact ENNReal.add_lt_top.mpr ⟨hωPos, hωNeg⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_z
  dsimp only [FPos, FNeg] at hae_eq
  rw [integral_congr_ae hae_eq,
    integral_sub (integrable_toReal_of_lintegral_ne_top hmFPos.aemeasurable hfinPos)
      (integrable_toReal_of_lintegral_ne_top hmFNeg.aemeasurable hfinNeg),
    integral_toReal hmFPos.aemeasurable haePos, integral_toReal hmFNeg.aemeasurable haeNeg,
    ← hlPos, ← hlNeg, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]

/-- Bochner conditional expectation identity for measurable $g(\theta_n, Z_n)$ when $\theta_n$
factors measurably through `spgHistory θ₁ Z n`. -/
theorem integral_cond_of_theta (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) {n : ℕ}
    (hfactor : ∃ fn : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) → EuclideanSpace ℝ ι,
      Measurable fn ∧ ∀ ω : Ω, θSeq n ω = fn (spgHistory θ₁ Z n ω))
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (θSeq n ω, Z n ω)) μ) :
    ∫ ω, g (θSeq n ω, Z n ω) ∂μ = ∫ ω, (∫ z, g (θSeq n ω, z) ∂(κ (θSeq n ω))) ∂μ := by
  rcases hfactor with ⟨fn, hfn, heq⟩
  have hθn : Measurable (θSeq n) := by
    rw [funext heq]; exact hfn.comp (measurable_spgHistory h.measurable_init h.measurable_noise n)
  have hcomp : Measurable
      (fun p : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι ↦
        g (fn p.1, p.2)) := hg.comp ((hfn.comp measurable_fst).prodMk measurable_snd)
  have hint' : Integrable (fun ω ↦ g (fn (spgHistory θ₁ Z n ω), Z n ω)) μ := by
    simp_rw [← heq]; exact hint
  have hi := integral_history_cond h hθn hcomp hint'; simp_rw [← heq] at hi; exact hi

/-- Martingale orthogonality: for any measurable history vector field `H`, the inner product
`⟪H (spgHistory θ₁ Z n ω), Z n ω⟫_ℝ` has zero expectation whenever `θSeq n` is measurable. -/
theorem integral_history_mul_inner_zero (h : IsMarkovZeroMeanNoise μ θSeq θ₁ Z κ) {n : ℕ}
    (hθn : Measurable (θSeq n))
    {H : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) → EuclideanSpace ℝ ι}
    (hH : Measurable H) : ∫ ω, ⟪H (spgHistory θ₁ Z n ω), Z n ω⟫_ℝ ∂μ = 0 := by
  by_cases hint : Integrable (fun ω ↦ ⟪H (spgHistory θ₁ Z n ω), Z n ω⟫_ℝ) μ
  · have hφ : Measurable
        (fun p : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι ↦
          ⟪H p.1, p.2⟫_ℝ) :=
      continuous_inner.measurable.comp ((hH.comp measurable_fst).prodMk measurable_snd)
    rw [integral_history_cond h hθn hφ hint]
    have hzero : ∀ ω : Ω, ∫ z, ⟪H (spgHistory θ₁ Z n ω), z⟫_ℝ ∂(κ (θSeq n ω)) = 0 := fun ω ↦ by
      have hid : Integrable (fun z ↦ z) (κ (θSeq n ω)) := h.integrable_id (θSeq n ω)
      rw [integral_inner hid (H (spgHistory θ₁ Z n ω)),
        h.integral_eq_zero (θSeq n ω), inner_zero_right]
    simp_rw [hzero, integral_zero]
  · exact integral_undef hint

end NoiseAPI
end MarkovNoise

/-! ### 4. Conditional LMGF, Norm-Squared MGF, Sub-Gaussianity, and Regularity -/

section CondMoments
variable {ι : Type*} [Fintype ι]

private lemma integrable_sum {α J : Type*} [MeasurableSpace α] (s : Finset J) {μ : Measure α}
    {f : J → α → ℝ} (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [funext fun x ↦ Finset.sum_cons ha]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Conditional LMGF $\Lambda(\lambda; \theta) = \log \int \exp\langle \lambda, z\rangle\,
d\kappa(\theta)(z)$. -/
def condLMGF (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (lam θ : EuclideanSpace ℝ ι) : ℝ := Real.log (∫ z, Real.exp ⟪lam, z⟫_ℝ ∂(κ θ))
lemma condLMGF_def (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (lam θ : EuclideanSpace ℝ ι) :
    condLMGF κ lam θ = Real.log (∫ z, Real.exp ⟪lam, z⟫_ℝ ∂(κ θ)) := by rfl
@[simp, grind =]
lemma condLMGF_zero_left (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ] (θ : EuclideanSpace ℝ ι) : condLMGF κ 0 θ = 0 := by rw [condLMGF_def]; simp

/-- Conditional MGF $M(\nu; \theta) = \int \exp(\nu \|z\|^2)\,d\kappa(\theta)(z)$ of $\|z\|^2$. -/
def condNormSqMGF (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (ν : ℝ) (θ : EuclideanSpace ℝ ι) : ℝ := ∫ z, Real.exp (ν * ‖z‖ ^ 2) ∂(κ θ)
lemma condNormSqMGF_def (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (ν : ℝ) (θ : EuclideanSpace ℝ ι) :
    condNormSqMGF κ ν θ = ∫ z, Real.exp (ν * ‖z‖ ^ 2) ∂(κ θ) := by rfl
@[simp, grind =]
lemma condNormSqMGF_zero_left (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ] (θ : EuclideanSpace ℝ ι) : condNormSqMGF κ 0 θ = 1 := by
  rw [condNormSqMGF_def]; simp

/-- Uniform conditional $\sigma$-sub-Gaussian noise assumption: $\sigma > 0$, exponential
integrability, and $\Lambda(\lambda; \theta) \le \frac{1}{2}\sigma^2 \|\lambda\|^2$. -/
def IsSubGaussianNoise (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (σ : ℝ) : Prop :=
  0 < σ ∧ (∀ lam θ : EuclideanSpace ℝ ι, Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) (κ θ)) ∧
    ∀ lam θ : EuclideanSpace ℝ ι, condLMGF κ lam θ ≤ (1 / 2 : ℝ) * σ ^ 2 * ‖lam‖ ^ 2
lemma isSubGaussianNoise_def (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (σ : ℝ) :
    IsSubGaussianNoise κ σ = (0 < σ ∧
      (∀ lam θ : EuclideanSpace ℝ ι, Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) (κ θ)) ∧
      ∀ lam θ : EuclideanSpace ℝ ι, condLMGF κ lam θ ≤ (1 / 2 : ℝ) * σ ^ 2 * ‖lam‖ ^ 2) := by rfl

/-- State-Lipschitz regularity of the conditional LMGF: $L_\Lambda \ge 0$ and
$|\Lambda(\lambda; \theta_1) - \Lambda(\lambda; \theta_2)| \le L_\Lambda \|\lambda\|^2
\|\theta_1 - \theta_2\|$. -/
def IsLipschitzCondLMGF (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (L_Λ : ℝ) : Prop :=
  0 ≤ L_Λ ∧ ∀ lam θ₁ θ₂ : EuclideanSpace ℝ ι,
    |condLMGF κ lam θ₁ - condLMGF κ lam θ₂| ≤ L_Λ * ‖lam‖ ^ 2 * ‖θ₁ - θ₂‖
lemma isLipschitzCondLMGF_def (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (L_Λ : ℝ) :
    IsLipschitzCondLMGF κ L_Λ = (0 ≤ L_Λ ∧ ∀ lam θ₁ θ₂ : EuclideanSpace ℝ ι,
      |condLMGF κ lam θ₁ - condLMGF κ lam θ₂| ≤ L_Λ * ‖lam‖ ^ 2 * ‖θ₁ - θ₂‖) := by rfl

section CondMomentsAPI
variable {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)}

@[simp, grind =]
lemma isSubGaussianNoise_iff {σ : ℝ} :
    IsSubGaussianNoise κ σ ↔ 0 < σ ∧
      (∀ lam θ : EuclideanSpace ℝ ι, Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) (κ θ)) ∧
      ∀ lam θ : EuclideanSpace ℝ ι, condLMGF κ lam θ ≤ (1 / 2 : ℝ) * σ ^ 2 * ‖lam‖ ^ 2 := by rfl
lemma IsSubGaussianNoise.pos_sigma {σ : ℝ} (h : IsSubGaussianNoise κ σ) : 0 < σ := by exact h.1
lemma IsSubGaussianNoise.integrable_exp_inner {σ : ℝ} (h : IsSubGaussianNoise κ σ)
    (lam θ : EuclideanSpace ℝ ι) : Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) (κ θ) := by
  exact h.2.1 lam θ
lemma IsSubGaussianNoise.condLMGF_le {σ : ℝ} (h : IsSubGaussianNoise κ σ)
    (lam θ : EuclideanSpace ℝ ι) : condLMGF κ lam θ ≤ (1 / 2 : ℝ) * σ ^ 2 * ‖lam‖ ^ 2 := by
  exact h.2.2 lam θ

private lemma integral_exp_inner_pos_of_ne_zero {ν₀ : Measure (EuclideanSpace ℝ ι)} (hν : ν₀ ≠ 0)
    {lam : EuclideanSpace ℝ ι} (hint : Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) ν₀) :
    0 < ∫ z, Real.exp ⟪lam, z⟫_ℝ ∂ν₀ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun z : EuclideanSpace ℝ ι ↦ Real.exp ⟪lam, z⟫_ℝ) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne'
  rw [hsupp, pos_iff_ne_zero]; exact Measure.measure_univ_ne_zero.mpr hν

/-- Exponential MGF form $\int \exp\langle\lambda, z\rangle\,d\kappa(\theta) \le
\exp(\frac{1}{2}\sigma^2\|\lambda\|^2)$ of `IsSubGaussianNoise` for Markov kernels. -/
theorem IsSubGaussianNoise.integral_exp_inner_le [IsMarkovKernel κ] {σ : ℝ}
    (h : IsSubGaussianNoise κ σ) (lam θ : EuclideanSpace ℝ ι) :
    ∫ z, Real.exp ⟪lam, z⟫_ℝ ∂(κ θ) ≤ Real.exp ((1 / 2 : ℝ) * σ ^ 2 * ‖lam‖ ^ 2) :=
  (Real.log_le_iff_le_exp (integral_exp_inner_pos_of_ne_zero (IsProbabilityMeasure.ne_zero (κ θ))
    (h.integrable_exp_inner lam θ))).mp (h.condLMGF_le lam θ)

/-- Nonnegativity $\Lambda(\lambda; \theta) \ge 0$ when $\kappa(\theta)$ is centered and
$\exp\langle\lambda, z\rangle$ is integrable. -/
theorem condLMGF_nonneg [IsMarkovKernel κ] {lam θ : EuclideanSpace ℝ ι}
    (hexp : Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) (κ θ))
    (hid : Integrable id (κ θ)) (hmean : ∫ z, z ∂(κ θ) = 0) : 0 ≤ condLMGF κ lam θ := by
  rw [condLMGF_def]; refine Real.log_nonneg ?_
  have hin_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ ⟪lam, z⟫_ℝ) (κ θ) :=
    (hid.norm.const_mul ‖lam‖).mono' (continuous_const.inner continuous_id).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm lam z)
  have hid' : Integrable (fun z ↦ z) (κ θ) := hid
  have h1 : (1 : ℝ) = ∫ z, (1 + ⟪lam, z⟫_ℝ) ∂(κ θ) := by
    rw [integral_add (integrable_const 1) hin_int, integral_const, probReal_univ, one_smul,
      integral_inner hid' lam, hmean, inner_zero_right, add_zero]
  rw [h1]; exact integral_mono ((integrable_const 1).add hin_int) hexp fun z ↦ by
    linarith [Real.add_one_le_exp ⟪lam, z⟫_ℝ]

/-- Nonnegativity $\Lambda(\lambda; \theta) \ge 0$ under `IsSubGaussianNoise` and zero mean. -/
theorem IsSubGaussianNoise.condLMGF_nonneg [IsMarkovKernel κ] {σ : ℝ}
    (hSG : IsSubGaussianNoise κ σ)
    (hzm : ∀ θ : EuclideanSpace ℝ ι, Integrable id (κ θ) ∧ ∫ z, z ∂(κ θ) = 0)
    (lam θ : EuclideanSpace ℝ ι) : 0 ≤ condLMGF κ lam θ :=
  Papers.arxiv_2311_07411.condLMGF_nonneg (hSG.integrable_exp_inner lam θ) (hzm θ).1 (hzm θ).2

@[simp, grind =]
lemma isLipschitzCondLMGF_iff {L_Λ : ℝ} :
    IsLipschitzCondLMGF κ L_Λ ↔ 0 ≤ L_Λ ∧ ∀ lam θ₁ θ₂ : EuclideanSpace ℝ ι,
      |condLMGF κ lam θ₁ - condLMGF κ lam θ₂| ≤ L_Λ * ‖lam‖ ^ 2 * ‖θ₁ - θ₂‖ := by rfl
lemma IsLipschitzCondLMGF.nonneg {L_Λ : ℝ} (h : IsLipschitzCondLMGF κ L_Λ) : 0 ≤ L_Λ := by
  exact h.1
lemma IsLipschitzCondLMGF.abs_sub_le {L_Λ : ℝ} (h : IsLipschitzCondLMGF κ L_Λ)
    (lam θ₁ θ₂ : EuclideanSpace ℝ ι) :
    |condLMGF κ lam θ₁ - condLMGF κ lam θ₂| ≤ L_Λ * ‖lam‖ ^ 2 * ‖θ₁ - θ₂‖ := by
  exact h.2 lam θ₁ θ₂

/-- Continuity of $\lambda \mapsto \Lambda(\lambda; \theta)$ for fixed $\theta$ under
`IsSubGaussianNoise`, via local coordinate-exponential domination and dominated convergence. -/
theorem continuous_condLMGF_left {σ : ℝ} (hSG : IsSubGaussianNoise κ σ)
    (θ : EuclideanSpace ℝ ι) : Continuous (fun lam ↦ condLMGF κ lam θ) := by
  classical
  have hM_cont : Continuous (fun lam : EuclideanSpace ℝ ι ↦ ∫ z, Real.exp ⟪lam, z⟫_ℝ ∂(κ θ)) := by
    rw [continuous_iff_continuousAt]; intro lam₀
    let R : ℝ := ‖lam₀‖ + 1; let m : ℝ := Fintype.card ι
    let bound : EuclideanSpace ℝ ι → ℝ := fun z ↦ Real.exp 0 +
      ∑ j : ι, (Real.exp ⟪(m * R) • EuclideanSpace.single j (1 : ℝ), z⟫_ℝ +
        Real.exp ⟪-(m * R) • EuclideanSpace.single j (1 : ℝ), z⟫_ℝ)
    have hbound_int : Integrable bound (κ θ) :=
      ((hSG.integrable_exp_inner 0 θ).congr (Filter.Eventually.of_forall fun _ ↦ by simp)).add
        (integrable_sum Finset.univ fun j _ ↦
          (hSG.integrable_exp_inner _ θ).add (hSG.integrable_exp_inner _ θ))
    refine continuousAt_of_dominated
      (Filter.Eventually.of_forall fun _ ↦
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
      ?_ hbound_int (Filter.Eventually.of_forall fun _ ↦
        (Real.continuous_exp.comp (continuous_id.inner continuous_const)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds lam₀ zero_lt_one] with lam hlam
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hlam_norm : ‖lam‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hlam; linarith [norm_sub_norm_le lam lam₀]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun j : ι ↦ R * |z j|)
      have hsum_le : ⟪lam, z⟫_ℝ ≤ (m * R) * |z j₀| := by
        rw [PiLp.inner_apply]
        calc ∑ i : ι, z i * lam i
          _ ≤ ∑ i : ι, R * |z i| := Finset.sum_le_sum fun i _ ↦ by
              have hi := (PiLp.norm_apply_le lam i).trans hlam_norm
              exact (le_abs_self _).trans <| by
                rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
          _ ≤ ∑ _i : ι, Finset.univ.sup' hne (fun j : ι ↦ R * |z j|) :=
              Finset.sum_le_sum fun i hi ↦ Finset.le_sup' (fun j : ι ↦ R * |z j|) hi
          _ = (m * R) * |z j₀| := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmax]; dsimp only [m]; ring
      have h1 : ⟪(m * R) • EuclideanSpace.single j₀ (1 : ℝ), z⟫_ℝ = (m * R) * z j₀ := by
        rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
      have h2 : ⟪-(m * R) • EuclideanSpace.single j₀ (1 : ℝ), z⟫_ℝ = -((m * R) * z j₀) := by
        rw [neg_smul, inner_neg_left, inner_smul_left, EuclideanSpace.inner_single_left]; simp
      have hexp_j₀ : Real.exp ((m * R) * |z j₀|) ≤
          Real.exp ⟪(m * R) • EuclideanSpace.single j₀ (1 : ℝ), z⟫_ℝ +
            Real.exp ⟪-(m * R) • EuclideanSpace.single j₀ (1 : ℝ), z⟫_ℝ := by
        rw [h1, h2]; rcases le_total 0 (z j₀) with hz | hz
        · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-((m * R) * z j₀))]
        · rw [abs_of_nonpos hz, mul_neg]; linarith [Real.exp_pos ((m * R) * z j₀)]
      have hterm_le := Finset.single_le_sum
        (f := fun j : ι ↦ Real.exp ⟪(m * R) • EuclideanSpace.single j (1 : ℝ), z⟫_ℝ +
          Real.exp ⟪-(m * R) • EuclideanSpace.single j (1 : ℝ), z⟫_ℝ)
        (fun _ _ ↦ by positivity) hj₀
      linarith [Real.exp_le_exp.mpr hsum_le, Real.exp_pos (0 : ℝ)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : ⟪lam, z⟫_ℝ = 0 := by rw [PiLp.inner_apply, hne]; simp
      have hsum_nn : 0 ≤ ∑ j : ι, (Real.exp ⟪(m * R) • EuclideanSpace.single j (1 : ℝ), z⟫_ℝ +
          Real.exp ⟪-(m * R) • EuclideanSpace.single j (1 : ℝ), z⟫_ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [bound]; linarith [Real.exp_le_exp.mpr h0.le]
  by_cases h0 : κ θ = 0
  · rw [show (fun lam ↦ condLMGF κ lam θ) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [condLMGF_def, h0]]
    exact continuous_const
  · exact hM_cont.log fun lam ↦
      (integral_exp_inner_pos_of_ne_zero h0 (hSG.integrable_exp_inner lam θ)).ne'

end CondMomentsAPI
end CondMoments

/-! ### 5. Concrete Non-Degenerate Rademacher Realization on `Fin 2 × Fin 2` -/

section FinTwoWitness

/-- Concrete two-state, two-action probability space realization constructed from an infinite
product of independent Rademacher sign vectors on `Fin 2 × Fin 2`, jointly satisfying
`IsWarmStart`, `IsMarkovZeroMeanNoise`, `IsSubGaussianNoise κ 1`, `IsLipschitzCondLMGF κ 0`, and
non-degeneracy `¬ Z 0 =ᵐ[μ] 0`. -/
theorem exists_rademacher_spg_witness_fin_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (θ₁ : Ω → EuclideanSpace ℝ (Fin 2 × Fin 2)) (ηSeq : ℕ → ℝ)
      (Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (κ : Kernel (EuclideanSpace ℝ (Fin 2 × Fin 2)) (EuclideanSpace ℝ (Fin 2 × Fin 2))),
      let _ := mΩ
      let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
      let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
      IsProbabilityMeasure μ ∧ IsWarmStart P c 1 hγ₀ hγ₁ ρ 1 θ₁ ∧
      IsMarkovZeroMeanNoise μ (spgIterate P c 1 hγ₀ hγ₁ ρ ηSeq θ₁ Z) θ₁ Z κ ∧
      IsSubGaussianNoise κ 1 ∧ IsLipschitzCondLMGF κ 0 ∧ ¬ Z 0 =ᵐ[μ] 0 := by
  let J := Fin 2 × Fin 2; let Ω := ℕ → (J → Bool); let E := EuclideanSpace ℝ J
  let μRad : Measure (J → Bool) := rademacherProductMeasure J
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μRad)
  let Z : ℕ → Ω → E := fun n ω ↦ rademacherEuclideanVec J (ω n)
  let νRad : Measure E := μRad.map (rademacherEuclideanVec J)
  let κ : Kernel E E := Kernel.const E νRad
  have hmRad : Measurable (rademacherEuclideanVec J) := by
    rw [rademacherEuclideanVec_def]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply j))
  have _ : IsProbabilityMeasure νRad :=
    (Measure.isProbabilityMeasure_map_iff hmRad.aemeasurable).mpr inferInstance
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1
  let ρ : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 1 := by norm_num
  let θStar : E := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let θ₁ : Ω → E := fun _ ↦ θStar; let ηSeq : ℕ → ℝ := spgStepSize 1 0
  refine ⟨Ω, inferInstance, μ, P, c, ρ, θ₁, ηSeq, Z, κ, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ ?_, zero_lt_one, θStar,
      softmaxOptLogits_mem_optimalParamSet P c hγ₀ hγ₁ hτ ρ, fun _ ↦ by simp [θ₁]⟩
    dsimp only [ρ]; rw [PMF.ofFintype_apply]; norm_num
  · have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦ hmRad.comp (measurable_pi_apply n)
    refine ⟨inferInstance, measurable_const, hZ_meas, ?_, ?_⟩
    · intro n φ hφ
      have hiid : iIndepFun Z μ := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μRad)
        (X := fun _ (b : J → Bool) ↦ rademacherEuclideanVec J b) (fun _ ↦ hmRad)
      have hfin_indep := hiid.indepFun_finset (Finset.range n) {n}
        (Finset.disjoint_singleton_right.mpr (by simp)) hZ_meas
      have hmL : Measurable (fun f : Finset.range n → E ↦
          (θStar, fun (i : Fin n) ↦ f ⟨i.1, Finset.mem_range.mpr i.isLt⟩)) :=
        measurable_const.prodMk (measurable_pi_iff.mpr fun (i : Fin n) ↦
          measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.isLt⟩ : Finset.range n))
      have hmR : Measurable (fun g : ({n} : Finset ℕ) → E ↦ g ⟨n, Finset.mem_singleton_self n⟩) :=
        measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
      have hindep : IndepFun (spgHistory θ₁ Z n) (Z n) μ := hfin_indep.comp hmL hmR
      have hH_meas := measurable_spgHistory (θ₁ := θ₁) measurable_const hZ_meas n
      have hmapZ : μ.map (Z n) = νRad := by
        have heval := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μRad) n).map_eq
        change μ.map (rademacherEuclideanVec J ∘ Function.eval n) =
          μRad.map (rademacherEuclideanVec J)
        rw [← Measure.map_map hmRad (measurable_pi_apply n), heval]
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map hH_meas.aemeasurable
        (hZ_meas n).aemeasurable).mp hindep
      rw [hmapZ] at hprod
      calc ∫⁻ ω, φ (spgHistory θ₁ Z n ω, Z n ω) ∂μ
        _ = ∫⁻ p, φ p ∂(μ.map (fun ω ↦ (spgHistory θ₁ Z n ω, Z n ω))) :=
            (lintegral_map hφ (hH_meas.prodMk (hZ_meas n))).symm
        _ = ∫⁻ p, φ p ∂((μ.map (spgHistory θ₁ Z n)).prod νRad) := by rw [hprod]
        _ = ∫⁻ h, (∫⁻ z, φ (h, z) ∂νRad) ∂(μ.map (spgHistory θ₁ Z n)) :=
            lintegral_prod φ hφ.aemeasurable
        _ = ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z) ∂νRad) ∂μ :=
            lintegral_map hφ.lintegral_prod_right' hH_meas
        _ = ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z)
              ∂(κ (spgIterate P c 1 hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω))) ∂μ := rfl
    · intro _θ
      have hsg := isSubgaussianVec_rademacherEuclideanVec J
      have hint_id : Integrable (fun z : E ↦ z) νRad :=
        (integrable_map_measure aestronglyMeasurable_id hmRad.aemeasurable).mpr
          (Integrable.of_bound hmRad.aestronglyMeasurable (√(Fintype.card J))
            (Filter.Eventually.of_forall fun b ↦ by
              simp only [Function.comp_apply, id_eq, norm_rademacherEuclideanVec, le_rfl]))
      refine ⟨hint_id, ?_⟩
      let mVec : E := ∫ z, z ∂νRad
      have hm0 : ⟪mVec, mVec⟫_ℝ = 0 := by
        dsimp only [mVec]; rw [← integral_inner hint_id mVec, integral_map hmRad.aemeasurable
          (continuous_const.inner continuous_id).aestronglyMeasurable]
        exact (hsg.hasSubgaussianMGF_inner mVec).integral_eq_zero
      exact inner_self_eq_zero.mp hm0
  · have hsg := isSubgaussianVec_rademacherEuclideanVec J
    have hint_z : ∀ lam : E, Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) νRad := fun lam ↦ by
      have hb := (hsg.hasSubgaussianMGF_inner lam).integrable_exp_mul 1
      simp only [one_mul] at hb
      exact (integrable_map_measure
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
        hmRad.aemeasurable).mpr hb
    refine ⟨zero_lt_one, fun lam _ ↦ hint_z lam, fun lam _θ ↦ ?_⟩
    rw [condLMGF_def]
    refine (Real.log_le_iff_le_exp (integral_exp_inner_pos_of_ne_zero
      (IsProbabilityMeasure.ne_zero νRad) (hint_z lam))).mpr ?_
    change ∫ z, Real.exp ⟪lam, z⟫_ℝ ∂(μRad.map (rademacherEuclideanVec J)) ≤
      Real.exp ((1 / 2 : ℝ) * 1 ^ 2 * ‖lam‖ ^ 2)
    have hexp_asm : AEStronglyMeasurable (fun z : E ↦ Real.exp ⟪lam, z⟫_ℝ)
        (μRad.map (rademacherEuclideanVec J)) :=
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    rw [integral_map hmRad.aemeasurable hexp_asm]
    have hmgf : ∫ b, Real.exp (1 * ⟪lam, rademacherEuclideanVec J b⟫_ℝ) ∂μRad ≤ _ :=
      (hsg.hasSubgaussianMGF_inner lam).mgf_le 1
    simp only [one_mul] at hmgf
    exact hmgf.trans (Real.exp_le_exp.mpr (by push_cast; linarith [sq_nonneg ‖lam‖]))
  · exact ⟨le_rfl, fun lam θ₁' θ₂' ↦ by
      simp [show condLMGF κ lam θ₁' = condLMGF κ lam θ₂' from rfl]⟩
  · intro hae
    have hfalse : ∀ᵐ _ω ∂μ, False := by
      filter_upwards [hae] with ω hω
      have h0 : ‖Z 0 ω‖ = 0 := by simp [hω]
      dsimp only [Z] at h0; rw [norm_rademacherEuclideanVec] at h0
      linarith [show (0 : ℝ) < √(Fintype.card J) by norm_num [J]]
    rw [ae_iff] at hfalse; simp at hfalse

end FinTwoWitness

end Papers.arxiv_2311_07411
