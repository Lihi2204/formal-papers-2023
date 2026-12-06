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

public import Papers.arxiv_2305_17568.EstimatorBounds
public import Papers.arxiv_2305_17568.PrimalDualRecursion
public import Papers.arxiv_2305_17568.ZeroHopDecayAndErratum

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linter.Style

/-!
# Exact Convergence (`Theorem 4.4`) and Episode-Horizon Erratum (`Theorem 4.6`)

Formalization of Section 4 (`Theorem 4.4`) and the episode-horizon and
logarithmic bounds supporting `Theorem 4.6` from Donghao Ying,
Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method
for Safe Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`):

* **Exact-setting convergence (`Theorem 4.4`)**: `thm_convergence_of_decay` establishes the
  repaired $\mathcal{O}(T^{-2/3}) + \mathcal{O}(\phi_0^{2\kappa})$ rate under explicit
  `HasShadowQDecay`, and `thm_convergence_zero_hop` proves the unconditional $\kappa = 0$ rate
  directly from `HasTransitionDecay` and `IsKHopParamPolicy mdp 0`.
* **Episode-horizon erratum and repair**: `sample_complexity_literal_H_erratum_counterexample`
  refutes both $\gamma^{2H} = \mathcal{O}(\epsilon^2)$ and $\gamma^{2H} = \mathcal{O}(\epsilon)$
  for literal $H = \lceil \log(1/\epsilon) \rceil$ at $\gamma = 9/10$, while
  `discount_pow_two_mul_le_sq` verifies $\gamma^{2H} \le \epsilon^2$ under the repaired horizon
  $H = \lceil \log(1/\epsilon) / (1 - \gamma) \rceil + 1$.

## Main declarations

* `Papers.arxiv_2305_17568.exactDualGrad`,
  `Papers.arxiv_2305_17568.exactTruncatedPolicyGrad`: exact-setting dual and truncated primal
  gradients.
* `Papers.arxiv_2305_17568.thm_convergence_of_decay`,
  `Papers.arxiv_2305_17568.thm_convergence_zero_hop`: Theorem 4.4.
* `Papers.arxiv_2305_17568.sample_complexity_literal_H_erratum_counterexample`,
  `Papers.arxiv_2305_17568.discount_pow_two_mul_le_sq`,
  `Papers.arxiv_2305_17568.ceil_div_one_sub_add_one_le`,
  `Papers.arxiv_2305_17568.neg_log_delta1_le`: Theorem 4.6 episode-horizon erratum counterexample
  and logarithmic / horizon bounds.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`, Section 4 (`file/4_convergence.tex`, lines 40–73) and
Appendix G (`app/appendix4.tex`,
lines 264–335).

## Formalization Notes

- In `file/4_convergence.tex` line 66 and `app/appendix4.tex` lines 308 and 317, the episode
  horizon $H = \log(1 / \epsilon)$ fails to satisfy $\gamma^{2H} = \mathcal{O}(\epsilon^2)$ or
  even $\mathcal{O}(\epsilon)$ when $\gamma > e^{-1/2}$; taking
  $H = \lceil \log(1 / \epsilon) / (1 - \gamma) \rceil + 1$ repairs the bias bound while
  preserving $H = \mathcal{O}(\log(1 / \epsilon))$.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section Theorem4_4

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Exact dual gradient vector $(g_i(\lambda_i^{\pi_\theta}) / n)_{i \in \mathcal{N}}$ in the
exact setting of Theorem 4.4. -/
def exactDualGrad (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (1 / (n : ℝ)) * prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)

/-- Definitional unfolding of `exactDualGrad`. -/
theorem exactDualGrad_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) :
    exactDualGrad mdp prob π θ = WithLp.toLp 2 fun i : Fin n ↦
      (1 / (n : ℝ)) * prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) :=
  by rfl

/-- Coordinatewise evaluation of `exactDualGrad`. -/
@[simp] theorem exactDualGrad_apply (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (i : Fin n) :
    exactDualGrad mdp prob π θ i =
      (1 / (n : ℝ)) * prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) :=
  by rfl

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Concatenated exact truncated policy gradient vector
$(\widehat{\nabla}_{\theta_i} \mathcal{L}(\theta, \mu))_{i \in \mathcal{N}}$ in the exact
setting of Theorem 4.4. -/
def exactTruncatedPolicyGrad (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (θ : GlobalParam Θ) (μ : Fin n → ℝ) : GlobalParam Θ :=
  WithLp.toLp 2 fun i : Fin n ↦ truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i

/-- Definitional unfolding of `exactTruncatedPolicyGrad`. -/
theorem exactTruncatedPolicyGrad_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (sBar : GlobalState S) (aBar : GlobalAction A)
    (θ : GlobalParam Θ) (μ : Fin n → ℝ) :
    exactTruncatedPolicyGrad mdp prob π κ sBar aBar θ μ =
      WithLp.toLp 2 fun i : Fin n ↦ truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i := by rfl

/-- Coordinatewise evaluation of `exactTruncatedPolicyGrad`. -/
@[simp] theorem exactTruncatedPolicyGrad_apply (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (i : Fin n) :
    exactTruncatedPolicyGrad mdp prob π κ sBar aBar θ μ i =
      truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i := by rfl

private theorem primal_iterate_mem {ThetaSet : Set (GlobalParam Θ)} (hclosed : IsClosed ThetaSet)
    (hconv : Convex ℝ ThetaSet) {η_θ : ℝ} {θ g_θ : ℕ → GlobalParam Θ} {T : ℕ}
    (hθ₀ : θ 0 ∈ ThetaSet)
    (hθ_upd : ∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t) (g_θ t)) :
    ∀ t ≤ T, θ t ∈ ThetaSet := by
  intro t ht
  induction t with
  | zero => exact hθ₀
  | succ t _ =>
    rw [hθ_upd t (Nat.lt_of_succ_le ht)]
    exact primalUpdateStep_mem ⟨θ 0, hθ₀⟩ hclosed hconv η_θ (θ t) (g_θ t)

private theorem thm_convergence_core (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r c_μ qErrMax : ℝ}
    (hn : 0 < n) (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hdual : HasDualInteriorBound mdp prob π ThetaSet μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ j lam, lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
      localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (hc_μ : 0 < c_μ) :
    ∃ C₁ Cq : ℝ, 0 < C₁ ∧ 0 < Cq ∧
      ∀ (T κ : ℕ) (η_μ η_θ qErr : ℝ)
        (θ : ℕ → GlobalParam Θ) (μ : ℕ → EuclideanSpace ℝ (Fin n)),
        1 ≤ T → 0 ≤ qErr → qErr ≤ qErrMax →
        η_μ = c_μ * (T : ℝ) ^ (1 / 3 : ℝ) →
        η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ) →
        θ 0 ∈ ThetaSet →
        (∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (exactDualGrad mdp prob π (θ t))) →
        (∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t)
          (exactTruncatedPolicyGrad mdp prob π κ sBar aBar (θ t) (μ (t + 1)).ofLp)) →
        μ (T + 1) ∈ dualBox n μBar →
        (∀ θ' ∈ ThetaSet, ∀ j,
          HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.f j) qErr ∧
          HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.g j) qErr) →
        ∃ tStar < T, θ tStar ∈ ThetaSet ∧ μ (tStar + 1) ∈ dualBox n μBar ∧
          stationarityGap mdp prob π ThetaSet μBar (θ tStar) (μ (tStar + 1)) ≤
            C₁ * (T : ℝ) ^ (-(2 / 3 : ℝ)) + Cq * qErr ^ 2 := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hμBar, _⟩ := (hasDualInteriorBound_iff mdp prob π ThetaSet μBar).mp hdual
  obtain ⟨M_L, M_θ, hML_pos, hMθ_pos, hMLθ⟩ :=
    lemma_properties_lagrangian_bound mdp prob π hutil hpol hμBar
  obtain ⟨hM_π_pos, hL_θ_pos, _⟩ :=
    (hasBoundedScoreAndSmoothUtilities_iff mdp prob π ThetaSet M_π L_θ).mp hpol
  let L_θθ : ℝ := (1 + μBar) * L_θ
  let L_θμ : ℝ := M_r * M_π / (1 - mdp.discount) ^ 2
  have hLθθ_pos : 0 < L_θθ := by dsimp only [L_θθ]; positivity
  have hLθμ_pos : 0 < L_θμ := by dsimp only [L_θμ]; positivity
  let K_q : ℝ := (n : ℝ) * (4 * ((1 + μBar) * M_π / (1 - mdp.discount)) ^ 2)
  have hKq_pos : 0 < K_q := by dsimp only [K_q]; positivity
  let ε_θ_max : ℝ := K_q * qErrMax ^ 2
  let G_θ_max : ℝ := M_θ + Real.sqrt ε_θ_max
  let A : ℝ := (L_θθ + G_θ_max) ^ 2 / (L_θμ ^ 2 * c_μ) + 8 * (L_θθ + G_θ_max) +
    16 * L_θμ ^ 2 * c_μ
  let C₁ : ℝ := 2 * A * (2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * c_μ)) +
    (n : ℝ) * μBar ^ 2 / c_μ ^ 2
  let Cq : ℝ := (2 * A / (8 * L_θμ ^ 2 * c_μ) + 2) * K_q
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hCq_pos : 0 < Cq := by dsimp only [Cq]; positivity
  refine ⟨C₁, Cq, hC₁_pos, hCq_pos, ?_⟩
  intro T κ η_μ η_θ qErr θ μ hT hq_nn hq_le hη_μ hη_θ hθ₀ hμ_upd hθ_upd hμ_last hdecay
  have htR_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have htR_pos : (0 : ℝ) < T := by positivity
  let p : ℝ := (T : ℝ) ^ (1 / 3 : ℝ)
  have hp_ge1 : 1 ≤ p := Real.one_le_rpow htR_ge1 (by norm_num)
  have hp_pos : 0 < p := by positivity
  have hp_pow3 : p ^ 3 = (T : ℝ) := by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul htR_pos.le]
    norm_num
  have hp_sq_inv : (p ^ 2)⁻¹ = (T : ℝ) ^ (-(2 / 3 : ℝ)) := by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul htR_pos.le, ← Real.rpow_neg htR_pos.le]
    norm_num
  have hη_μ_pos : 0 < η_μ := by rw [hη_μ]; positivity
  have hθ_mem := primal_iterate_mem hclosed hconv hθ₀ hθ_upd
  let ε_θ : ℝ := (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr
  have hε_θ_eq : ε_θ = K_q * qErr ^ 2 := by
    dsimp only [ε_θ, K_q]; rw [estimatorEps3_def]; ring
  have hε_θ_nn : 0 ≤ ε_θ := by rw [hε_θ_eq]; exact mul_nonneg hKq_pos.le (sq_nonneg _)
  have hε_θ_le : ε_θ ≤ ε_θ_max := by
    rw [hε_θ_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nn hq_le 2) hKq_pos.le
  have hgrad_err : ∀ t < T,
      ‖exactDualGrad mdp prob π (θ t) -
          gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
            prob.lagrangian mdp (evalParamPolicy π (θ t)) μ''.ofLp) (μ t)‖ ^ 2 ≤ (0 : ℝ) ∧
      ‖exactTruncatedPolicyGrad mdp prob π κ sBar aBar (θ t) (μ (t + 1)).ofLp -
          gradient (fun θ'' ↦
            prob.lagrangian mdp (evalParamPolicy π θ'') (μ (t + 1)).ofLp) (θ t)‖ ^ 2 ≤ ε_θ := by
    intro t ht
    have hθt := hθ_mem t ht.le
    have hμt : μ (t + 1) ∈ dualBox n μBar :=
      hμ_upd t ht ▸ dualUpdateStep_mem hμBar.le η_μ (exactDualGrad mdp prob π (θ t))
    have hex := estimator_exact_setting_error mdp prob π κ sBar aBar hμBar.le hq_nn hutil
      hpol hθt (μ (t + 1)) hμt (fun j ↦ (hdecay (θ t) hθt j).1)
      (fun j ↦ (hdecay (θ t) hθt j).2)
    have hdual_eq :
        gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
            prob.lagrangian mdp (evalParamPolicy π (θ t)) μ''.ofLp) (μ t) =
          gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
            prob.lagrangian mdp (evalParamPolicy π (θ t)) μ''.ofLp) (μ (t + 1)) := by
      rw [(hasGradientAt_lagrangianParam_dual mdp prob π (θ t) (μ t)).gradient,
        (hasGradientAt_lagrangianParam_dual mdp prob π (θ t) (μ (t + 1))).gradient]
    refine ⟨?_, hex.2.2⟩
    rw [hdual_eq]; exact hex.1.le
  obtain ⟨tStar, htStar_lt, htStar_θ, htStar_μ, hgap⟩ :=
    exists_time_stationarityGap_le_of_grad_bound mdp prob π hutil hpol hμBar hMr_pos hMr hclosed
      hconv hη_μ_pos hη_θ (fun θ' hθ' μ' hμ' ↦ (hMLθ θ' hθ' μ' hμ').1)
      (fun θ' hθ' μ' hμ' ↦ (hMLθ θ' hθ' μ' hμ').2) hT hθ₀ hθ_upd hμ_upd hμ_last
      (fun t ht ↦ (hgrad_err t ht).1) (fun t ht ↦ (hgrad_err t ht).2)
  refine ⟨tStar, htStar_lt, htStar_θ, htStar_μ, hgap.trans ?_⟩
  let G_θ : ℝ := M_θ + Real.sqrt ε_θ
  have hG_le : G_θ ≤ G_θ_max := add_le_add le_rfl (Real.sqrt_le_sqrt hε_θ_le)
  have hG_nn : 0 ≤ G_θ := by dsimp only [G_θ]; positivity
  have hfac1 : (L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) + 16 * L_θμ ^ 2 * η_μ ≤
      A * p := by
    have h1 : (L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) ≤
        ((L_θθ + G_θ_max) ^ 2 / (L_θμ ^ 2 * c_μ)) * p := by
      rw [hη_μ]
      have hsq : (L_θθ + G_θ) ^ 2 ≤ (L_θθ + G_θ_max) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hinv : p⁻¹ ≤ p := (inv_le_one_of_one_le₀ hp_ge1).trans hp_ge1
      calc
        (L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * (c_μ * p))
            = ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * c_μ)) * p⁻¹ := by ring
        _ ≤ ((L_θθ + G_θ_max) ^ 2 / (L_θμ ^ 2 * c_μ)) * p := by gcongr
    have h2 : 8 * (L_θθ + G_θ) ≤ 8 * (L_θθ + G_θ_max) * p := by
      calc
        8 * (L_θθ + G_θ) ≤ 8 * (L_θθ + G_θ_max) := by linarith
        _ = 8 * (L_θθ + G_θ_max) * 1 := (mul_one _).symm
        _ ≤ 8 * (L_θθ + G_θ_max) * p := mul_le_mul_of_nonneg_left hp_ge1 (by positivity)
    have h3 : 16 * L_θμ ^ 2 * η_μ = 16 * L_θμ ^ 2 * c_μ * p := by rw [hη_μ]; ring
    dsimp only [A]; linarith
  have hfac2 : 2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
      ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * 0 ≤
      (2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * c_μ)) / (T : ℝ) + ε_θ / (8 * L_θμ ^ 2 * c_μ * p) := by
    rw [mul_zero, add_zero, hη_μ]
    have hterm2 : (n : ℝ) * μBar ^ 2 / (2 * (c_μ * p) * (T : ℝ)) ≤
        ((n : ℝ) * μBar ^ 2 / (2 * c_μ)) / (T : ℝ) := by
      rw [show (n : ℝ) * μBar ^ 2 / (2 * (c_μ * p) * (T : ℝ)) =
        (((n : ℝ) * μBar ^ 2 / (2 * c_μ)) / (T : ℝ)) * p⁻¹ by ring]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp_ge1)
    have hterm3 : ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * (c_μ * p)) ≤
        ε_θ / (8 * L_θμ ^ 2 * c_μ * p) :=
      div_le_div_of_nonneg_left hε_θ_nn (by positivity) (by linarith)
    linarith [show 2 * M_L / (T : ℝ) + ((n : ℝ) * μBar ^ 2 / (2 * c_μ)) / (T : ℝ) =
      (2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * c_μ)) / (T : ℝ) by ring]
  have hfac2_nn : 0 ≤ 2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
      ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * 0 := by positivity
  have hprod : 2 * ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) +
        16 * L_θμ ^ 2 * η_μ) *
      (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
        ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * 0) ≤
      2 * A * (2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * c_μ)) * (T : ℝ) ^ (-(2 / 3 : ℝ)) +
        (2 * A / (8 * L_θμ ^ 2 * c_μ)) * ε_θ := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hfac1 zero_le_two) hfac2 hfac2_nn
      (by positivity)
    refine hmul.trans_eq ?_
    have hpt : p / (T : ℝ) = (T : ℝ) ^ (-(2 / 3 : ℝ)) := by
      calc p / (T : ℝ) = p / p ^ 3 := by rw [hp_pow3]
        _ = (p ^ 2)⁻¹ := by field_simp [hp_pos.ne']
        _ = (T : ℝ) ^ (-(2 / 3 : ℝ)) := hp_sq_inv
    have heq : 2 * (A * p) * ((2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * c_μ)) / (T : ℝ) +
          ε_θ / (8 * L_θμ ^ 2 * c_μ * p)) =
        2 * A * (2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * c_μ)) * (p / (T : ℝ)) +
          (2 * A / (8 * L_θμ ^ 2 * c_μ)) * ε_θ := by
      field_simp [hp_pos.ne', htR_pos.ne', hLθμ_pos.ne', hc_μ.ne']
    rw [heq, hpt]
  have hdual_sq : (Real.sqrt n * μBar / η_μ + Real.sqrt 0) ^ 2 =
      ((n : ℝ) * μBar ^ 2 / c_μ ^ 2) * (T : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [Real.sqrt_zero, add_zero, hη_μ]
    change (Real.sqrt n * μBar / (c_μ * p)) ^ 2 = _
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow, ← hp_sq_inv]
    field_simp [hc_μ.ne', hp_pos.ne']
  have htail : (2 * A / (8 * L_θμ ^ 2 * c_μ) + 2) * ε_θ = Cq * qErr ^ 2 := by
    rw [hε_θ_eq]; dsimp only [Cq]; ring
  dsimp only [C₁]
  linarith

/-- **Repaired Theorem 4.4 (Exact setting)**: under Assumptions 4.1–4.3 and explicit shadow-Q decay
$c_0 \phi_0^\kappa$ with $0 \le \phi_0 \le 1$, exact-setting Algorithm 1 with step sizes
$\eta_\mu = c_\mu T^{1/3}$ and $\eta_\theta = 1 / (L_{\theta\theta} + 4 L_{\theta\mu}^2 \eta_\mu)$
reaches an iterate $t^\star < T$ with
$\mathcal{E}(\theta^{t^\star}, \mu^{t^\star+1}) \le C_1 T^{-2/3} + C_2 \phi_0^{2\kappa}$,
where $C_1, C_2 > 0$ are independent of $T$ and $\kappa$. -/
theorem thm_convergence_of_decay (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r c_μ c₀ φ₀ : ℝ}
    (hn : 0 < n) (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hdual : HasDualInteriorBound mdp prob π ThetaSet μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ j lam, lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
      localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    (hc_μ : 0 < c_μ) (hc₀ : 0 ≤ c₀) (hφ₀₀ : 0 ≤ φ₀) (hφ₀₁ : φ₀ ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (T κ : ℕ) (η_μ η_θ : ℝ)
        (θ : ℕ → GlobalParam Θ) (μ : ℕ → EuclideanSpace ℝ (Fin n)),
        1 ≤ T →
        η_μ = c_μ * (T : ℝ) ^ (1 / 3 : ℝ) →
        η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ) →
        θ 0 ∈ ThetaSet →
        (∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (exactDualGrad mdp prob π (θ t))) →
        (∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t)
          (exactTruncatedPolicyGrad mdp prob π κ sBar aBar (θ t) (μ (t + 1)).ofLp)) →
        μ (T + 1) ∈ dualBox n μBar →
        (∀ θ' ∈ ThetaSet, ∀ j,
          HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.f j) (c₀ * φ₀ ^ κ) ∧
          HasShadowQDecay mdp κ (evalParamPolicy π θ') j (prob.g j) (c₀ * φ₀ ^ κ)) →
        ∃ tStar < T, θ tStar ∈ ThetaSet ∧ μ (tStar + 1) ∈ dualBox n μBar ∧
          stationarityGap mdp prob π ThetaSet μBar (θ tStar) (μ (tStar + 1)) ≤
            C₁ * (T : ℝ) ^ (-(2 / 3 : ℝ)) + C₂ * φ₀ ^ (2 * κ) := by
  obtain ⟨C₁, Cq, hC₁, hCq, hcore⟩ := thm_convergence_core mdp prob π sBar aBar hn hutil hpol
    hdual hMr_pos hMr hclosed hconv hc_μ
  refine ⟨C₁, Cq * c₀ ^ 2 + 1, hC₁, by positivity, ?_⟩
  intro T κ η_μ η_θ θ μ hT hη_μ hη_θ hθ₀ hμ_upd hθ_upd hμ_last hdecay
  have hq_nn : 0 ≤ c₀ * φ₀ ^ κ := mul_nonneg hc₀ (pow_nonneg hφ₀₀ κ)
  have hq_le : c₀ * φ₀ ^ κ ≤ c₀ := mul_le_of_le_one_right hc₀ (pow_le_one₀ hφ₀₀ hφ₀₁)
  obtain ⟨tStar, htStar, hθt, hμt, hgap⟩ := hcore T κ η_μ η_θ (c₀ * φ₀ ^ κ) θ μ hT hq_nn hq_le
    hη_μ hη_θ hθ₀ hμ_upd hθ_upd hμ_last hdecay
  refine ⟨tStar, htStar, hθt, hμt, hgap.trans ?_⟩
  have hpow : (c₀ * φ₀ ^ κ) ^ 2 = c₀ ^ 2 * φ₀ ^ (2 * κ) := by
    rw [mul_pow, ← pow_mul, mul_comm κ 2]
  rw [hpow]
  have hle : Cq * (c₀ ^ 2 * φ₀ ^ (2 * κ)) ≤ (Cq * c₀ ^ 2 + 1) * φ₀ ^ (2 * κ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hφ₀₀ (2 * κ))
  linarith

/-- **Unconditional $0$-hop Theorem 4.4**: under Assumptions 3.2,
3.3 ($\kappa = 0$), and 4.1–4.3 alone (with no external `HasShadowQDecay` hypothesis), exact-setting
Algorithm 1 with $\eta_\mu = c_\mu T^{1/3}$ achieves
$\mathcal{E}(\theta^{t^\star}, \mu^{t^\star+1}) \le C_1 T^{-2/3} +
C_2 \left(\frac{2\gamma\chi M_r}{2 - \gamma\chi}\right)^2$,
where the truncation bias vanishes whenever $\gamma = 0$ or $\chi = 0$. -/
theorem thm_convergence_zero_hop (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {ω χ L_lam M_π L_θ μBar c_μ : ℝ}
    (hn : 0 < n) (hdec : HasTransitionDecay mdp ω χ) (hkhop : IsKHopParamPolicy mdp 0 π)
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hdual : HasDualInteriorBound mdp prob π ThetaSet μBar)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (hc_μ : 0 < c_μ) :
    ∃ M_r C₁ C₂ : ℝ, 0 < M_r ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (T : ℕ) (η_μ η_θ : ℝ)
        (θ : ℕ → GlobalParam Θ) (μ : ℕ → EuclideanSpace ℝ (Fin n)),
        1 ≤ T →
        η_μ = c_μ * (T : ℝ) ^ (1 / 3 : ℝ) →
        η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ) →
        θ 0 ∈ ThetaSet →
        (∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (exactDualGrad mdp prob π (θ t))) →
        (∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t)
          (exactTruncatedPolicyGrad mdp prob π 0 sBar aBar (θ t) (μ (t + 1)).ofLp)) →
        μ (T + 1) ∈ dualBox n μBar →
        ∃ tStar < T, θ tStar ∈ ThetaSet ∧ μ (tStar + 1) ∈ dualBox n μBar ∧
          stationarityGap mdp prob π ThetaSet μBar (θ tStar) (μ (tStar + 1)) ≤
            C₁ * (T : ℝ) ^ (-(2 / 3 : ℝ)) +
              C₂ * (2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ)) ^ 2 := by
  obtain ⟨M_r, hMr_pos, hMr⟩ := lemma_properties_shadowReward_bound mdp prob hutil
  let q0 : ℝ := 2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ)
  have hdec' := (hasTransitionDecay_def mdp ω χ).mp hdec
  have hχ : 0 ≤ χ := hdec'.2.1
  have hden : 0 < 2 - mdp.discount * χ := sub_pos.mpr hdec'.2.2.1
  have hγ : 0 ≤ mdp.discount := mdp.discount_nonneg
  have hq0_nn : 0 ≤ q0 := by dsimp only [q0]; positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hcore⟩ := thm_convergence_core mdp prob π sBar aBar hn hutil hpol
    hdual hMr_pos (fun j lam hlam ↦ (hMr j lam hlam).2) hclosed hconv hc_μ
  refine ⟨M_r, C₁, C₂, hMr_pos, hC₁, hC₂, fun T η_μ η_θ θ μ hT hη_μ hη_θ hθ₀ hμ_upd hθ_upd
      hμ_last ↦ ?_⟩
  have hdec0 : ∀ θ' ∈ ThetaSet, ∀ j,
      HasShadowQDecay mdp 0 (evalParamPolicy π θ') j (prob.f j) q0 ∧
      HasShadowQDecay mdp 0 (evalParamPolicy π θ') j (prob.g j) q0 := fun θ' _ j ↦ by
    have hloc := localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ') j
    have hf : ∀ p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ') p| ≤ M_r := fun p ↦ by
      rw [shadowReward_def]; exact (abs_apply_le_localOccL2Norm _ p).trans (hMr j _ hloc).1
    have hg : ∀ p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ') p| ≤ M_r := fun p ↦ by
      rw [shadowReward_def]; exact (abs_apply_le_localOccL2Norm _ p).trans (hMr j _ hloc).2
    have hpi0 := (isKHopParamPolicy_def mdp 0 π).mp hkhop θ'
    exact ⟨hasShadowQDecay_zero_of_transitionDecay mdp hdec _ hpi0 j (prob.f j) hf,
      hasShadowQDecay_zero_of_transitionDecay mdp hdec _ hpi0 j (prob.g j) hg⟩
  exact hcore T 0 η_μ η_θ q0 θ μ hT hq0_nn le_rfl hη_μ hη_θ hθ₀ hμ_upd hθ_upd hμ_last hdec0

end Theorem4_4

/-! ### 2. Episode-Horizon Erratum (`Theorem 4.6`) and Logarithmic Bounds -/

section HorizonAndLogBounds

/-- **Erratum counterexample for `Theorem 4.6`** (`file/4_convergence.tex:66`,
`app/appendix4.tex:308, 317`): with literal episode length $H = \lceil \log(1 / \epsilon) \rceil$
and discount $\gamma = 9 / 10$, we have $\gamma^{2H} = \Omega(\epsilon^{2 \log(10/9)})$ where
$2 \log(10 / 9) \le 2 / 9 < 1$, refuting both $\gamma^{2H} = \mathcal{O}(\epsilon^2)$ and
$\gamma^{2H} = \mathcal{O}(\epsilon)$ for small $\epsilon \in (0, 1)$. -/
theorem sample_complexity_literal_H_erratum_counterexample :
    let γ : ℝ := 9 / 10
    ∀ C : ℝ, 0 < C → ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧
      let H : ℕ := Nat.ceil (Real.log (1 / eps))
      C * eps < γ ^ (2 * H) ∧ C * eps ^ 2 < γ ^ (2 * H) := by
  intro γ C hC
  let m : ℝ := min 1 (81 / (100 * (C + 1)))
  have hm_pos : 0 < m := lt_min zero_lt_one (by positivity)
  have hm_le1 : m ≤ 1 := min_le_left _ _
  have hm_leC : m ≤ 81 / (100 * (C + 1)) := min_le_right _ _
  let eps : ℝ := (1 / 2 : ℝ) * m ^ 2
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have heps_le_half : eps ≤ 1 / 2 := by
    dsimp only [eps]
    have : m ^ 2 ≤ 1 := by nlinarith
    linarith
  have heps_lt1 : eps < 1 := lt_of_le_of_lt heps_le_half (by norm_num)
  let H : ℕ := Nat.ceil (Real.log (1 / eps))
  have hlog_pos : 0 < Real.log (1 / eps) := Real.log_pos (one_lt_one_div heps_pos heps_lt1)
  have hH_lt : (H : ℝ) < Real.log (1 / eps) + 1 := Nat.ceil_lt_add_one hlog_pos.le
  have h2H_le : ((2 * H : ℕ) : ℝ) ≤ 2 * Real.log (1 / eps) + 2 := by
    push_cast; linarith
  have hpow_ge : (γ ^ (2 * Real.log (1 / eps) + 2)) ≤ γ ^ (2 * H) := by
    rw [← Real.rpow_natCast γ (2 * H)]
    exact Real.rpow_le_rpow_of_exponent_ge (by dsimp only [γ]; norm_num)
      (by dsimp only [γ]; norm_num) h2H_le
  have hlog_sub : Real.log (10 / 9 : ℝ) ≤ 1 / 4 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog_neg_eq : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hγ_split : γ ^ (2 * Real.log (1 / eps) + 2) =
      (81 / 100 : ℝ) * eps ^ (2 * Real.log (10 / 9 : ℝ)) := by
    rw [Real.rpow_add (by dsimp only [γ]; norm_num : (0 : ℝ) < γ)]
    have hγ2 : γ ^ (2 : ℝ) = (81 / 100 : ℝ) := by
      dsimp only [γ]; norm_cast; norm_num
    rw [hγ2, mul_comm, Real.rpow_def_of_pos (by dsimp only [γ]; norm_num : (0 : ℝ) < γ)]
    dsimp only [γ]
    rw [hlog_neg_eq]
    have hlog_eps : Real.log (1 / eps) = -Real.log eps := by rw [one_div, Real.log_inv]
    rw [hlog_eps]
    have heq : -(Real.log (10 / 9 : ℝ)) * (2 * -Real.log eps) =
        Real.log eps * (2 * Real.log (10 / 9 : ℝ)) := by ring
    rw [heq, ← Real.rpow_def_of_pos heps_pos]
  have hsqrt_le : eps ^ (1 / 2 : ℝ) ≤ eps ^ (2 * Real.log (10 / 9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge heps_pos heps_lt1.le (by linarith)
  have heps_sqrt : eps ^ (1 / 2 : ℝ) = (1 / Real.sqrt 2) * m := by
    rw [← Real.sqrt_eq_rpow]
    dsimp only [eps]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hm_pos.le, one_div, Real.sqrt_inv, one_div]
  have hlt_sqrt : C * eps < (81 / 100 : ℝ) * eps ^ (1 / 2 : ℝ) := by
    rw [heps_sqrt]
    have hm_bound : C * ((1 / 2 : ℝ) * m) < 81 / 100 * (1 / Real.sqrt 2) := by
      have h1 : C * m ≤ 81 / 100 * (C / (C + 1)) :=
        (mul_le_mul_of_nonneg_left hm_leC hC.le).trans_eq (by
          have hC1 : C + 1 ≠ 0 := by linarith
          field_simp [hC1])
      have h2 : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have h3 : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
        have hsq2_lt : Real.sqrt 2 < 2 := by
          nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr zero_lt_two) hsq2_lt
      calc
        C * ((1 / 2 : ℝ) * m) = (1 / 2 : ℝ) * (C * m) := by ring
        _ ≤ (1 / 2 : ℝ) * (81 / 100 * (C / (C + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ < (1 / 2 : ℝ) * (81 / 100) := by
            have : (0 : ℝ) < 81 / 100 := by norm_num
            nlinarith
        _ < (1 / Real.sqrt 2) * (81 / 100) := by nlinarith
        _ = 81 / 100 * (1 / Real.sqrt 2) := by ring
    change C * ((1 / 2 : ℝ) * m ^ 2) < _
    calc
      C * ((1 / 2 : ℝ) * m ^ 2) = (C * ((1 / 2 : ℝ) * m)) * m := by ring
      _ < (81 / 100 * (1 / Real.sqrt 2)) * m := mul_lt_mul_of_pos_right hm_bound hm_pos
      _ ≤ (81 / 100 : ℝ) * ((1 / Real.sqrt 2) * m) := by ring_nf; rfl
  have hC_eps : C * eps < γ ^ (2 * H) :=
    lt_of_lt_of_le (lt_of_lt_of_le hlt_sqrt (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)))
      (hγ_split ▸ hpow_ge)
  have heps_sq_le : C * eps ^ 2 < C * eps := by
    have : eps ^ 2 < eps := by nlinarith
    exact mul_lt_mul_of_pos_left this hC
  exact ⟨eps, heps_pos, heps_lt1, hC_eps, lt_trans heps_sq_le hC_eps⟩

/-- Repaired episode-horizon bound for Theorem 4.6: for $0 \le \gamma < 1$, $0 < \epsilon \le 1$,
and $H = \lceil \log(1 / \epsilon) / (1 - \gamma) \rceil + 1$, we have $\gamma^{2H} \le \epsilon^2$
and $1 \le H$. -/
theorem discount_pow_two_mul_le_sq {γ eps : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (heps₀ : 0 < eps)
    (_heps₁ : eps ≤ 1) :
    let H : ℕ := Nat.ceil (Real.log (1 / eps) / (1 - γ)) + 1
    1 ≤ H ∧ γ ^ (2 * H) ≤ eps ^ 2 := by
  intro H
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  refine ⟨Nat.le_add_left 1 _, ?_⟩
  rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
  · rw [zero_pow (by omega)]; exact sq_nonneg eps
  · have hH_ge : Real.log (1 / eps) / (1 - γ) ≤ (H : ℝ) := by
      have hc := Nat.le_ceil (Real.log (1 / eps) / (1 - γ))
      dsimp only [H]; push_cast; linarith
    have hlogγ : Real.log γ ≤ -(1 - γ) := by
      linarith [Real.log_le_sub_one_of_pos hγ_pos]
    have hmul : (H : ℝ) * Real.log γ ≤ Real.log eps := by
      have h2 : (H : ℝ) * Real.log γ ≤ (H : ℝ) * (-(1 - γ)) :=
        mul_le_mul_of_nonneg_left hlogγ (Nat.cast_nonneg H)
      have h3 : (Real.log (1 / eps) / (1 - γ)) * (-(1 - γ)) = Real.log eps := by
        rw [one_div, Real.log_inv]; field_simp [h1γ.ne']
      have h4 : (H : ℝ) * (-(1 - γ)) ≤ (Real.log (1 / eps) / (1 - γ)) * (-(1 - γ)) :=
        mul_le_mul_of_nonpos_right hH_ge (by linarith)
      linarith
    have hγH : γ ^ H ≤ eps := by
      rw [← Real.rpow_natCast γ H, Real.rpow_def_of_pos hγ_pos, mul_comm]
      exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log heps₀)
    have heq : γ ^ (2 * H) = (γ ^ H) ^ 2 := by rw [mul_comm 2 H, pow_mul]
    rw [heq]
    exact pow_le_pow_left₀ (pow_nonneg hγ₀ H) hγH 2

/-- Upper bound on the repaired episode length $H = \lceil \log(1 / \epsilon) / (1 - \gamma) \rceil
+ 1$ as $\mathcal{O}(\log(1 / \epsilon))$ for $0 < \epsilon \le 1 / 2$. -/
theorem ceil_div_one_sub_add_one_le {γ eps : ℝ} (hγ₁ : γ < 1) (heps₀ : 0 < eps)
    (heps_half : eps ≤ 1 / 2) :
    ((Nat.ceil (Real.log (1 / eps) / (1 - γ)) + 1 : ℕ) : ℝ) ≤
      (1 / (1 - γ) + 2 / Real.log 2) * Real.log (1 / eps) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (1 / eps) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ heps₀).mpr (by linarith))
  have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / eps) := by
    calc
      (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (2 / Real.log 2) * Real.log (1 / eps) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have hceil : (Nat.ceil (Real.log (1 / eps) / (1 - γ)) : ℝ) <
      Real.log (1 / eps) / (1 - γ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (hlog2.le.trans hlog_ge) h1γ.le)
  push_cast
  have hsum : Real.log (1 / eps) / (1 - γ) + (2 / Real.log 2) * Real.log (1 / eps) =
      (1 / (1 - γ) + 2 / Real.log 2) * Real.log (1 / eps) := by ring
  linarith

/-- Comparison of refined union-bound failure probability
$\delta_1 = \delta / (n(n + 2)(T + 1))$ with Theorem 4.6's parameter
$\delta_0 = \delta / (2n(T + 1))$: $2 - 8 \log \delta_1$ is bounded by a constant multiple
(depending only on $n$) of $-\log \delta_0$. -/
theorem neg_log_delta1_le {n T : ℕ} {δ : ℝ} (hn : 0 < n) (hT : 0 < T) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) :
    let δ₀ : ℝ := δ / (2 * (n : ℝ) * ((T : ℝ) + 1))
    let δ₁ : ℝ := δ / (((n : ℝ) * ((n : ℝ) + 2)) * ((T : ℝ) + 1))
    0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < δ₁ ∧ δ₁ < 1 ∧
      Real.log 2 ≤ -Real.log δ₀ ∧
      2 - 8 * Real.log δ₁ ≤
        (2 / Real.log 2 + 8 * (1 + Real.log (((n : ℝ) + 2) / 2) / Real.log 2)) *
          (-Real.log δ₀) := by
  intro δ₀ δ₁
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ 1 / 4 := by
    dsimp only [δ₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hδ₁_lt : δ₁ < 1 := by
    dsimp only [δ₁]
    rw [div_lt_one (by positivity)]
    have hnn : (3 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) := by nlinarith
    have hmul : (6 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) * ((T : ℝ) + 1) := by nlinarith
    linarith
  have hinv₀ : 4 ≤ 1 / δ₀ := (le_div_iff₀ hδ₀_pos).mpr (by linarith)
  have hlog_ge : Real.log 2 ≤ -Real.log δ₀ := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log zero_lt_two (by linarith)
  have hδ₁_eq : δ₁ = (2 / ((n : ℝ) + 2)) * δ₀ := by
    dsimp only [δ₀, δ₁]; field_simp [hn_pos.ne']
  have hlog_eq : -Real.log δ₁ = Real.log (((n : ℝ) + 2) / 2) + (-Real.log δ₀) := by
    rw [hδ₁_eq, Real.log_mul (by positivity) hδ₀_pos.ne', neg_add, ← Real.log_inv, inv_div]
  have hlog_nn : 0 ≤ Real.log (((n : ℝ) + 2) / 2) := Real.log_nonneg (by linarith)
  have hlog_bound : Real.log (((n : ℝ) + 2) / 2) ≤
      (Real.log (((n : ℝ) + 2) / 2) / Real.log 2) * (-Real.log δ₀) := by
    calc
      Real.log (((n : ℝ) + 2) / 2) =
          (Real.log (((n : ℝ) + 2) / 2) / Real.log 2) * Real.log 2 := by
        field_simp [hlog2.ne']
      _ ≤ (Real.log (((n : ℝ) + 2) / 2) / Real.log 2) * (-Real.log δ₀) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have h2_bound : (2 : ℝ) ≤ (2 / Real.log 2) * (-Real.log δ₀) := by
    calc
      (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (2 / Real.log 2) * (-Real.log δ₀) := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  refine ⟨hδ₀_pos, hδ₀_le, hδ₁_pos, hδ₁_lt, hlog_ge, ?_⟩
  linarith

end HorizonAndLogBounds

attribute [nolint defsWithUnderscore] exactDualGrad exactTruncatedPolicyGrad

end Papers.arxiv_2305_17568
