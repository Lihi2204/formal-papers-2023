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

public import Papers.arxiv_2305_17568.DualityAndProperties
public import Papers.arxiv_2305_17568.TDSubroutineAndProps
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linter.Style
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Estimator Bounds for Decentralized Primal-Dual Actor-Critic

Formalization of the Algorithm 1 empirical estimators, Hilbert-space empirical mean
concentration via McDiarmid's inequality, Proposition G.1, and Remarks G.2–G.3 from Donghao
Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic
Method for Safe Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.trajLocalOccupancy`,
  `Papers.arxiv_2305_17568.empiricalLocalOccupancy`,
  `Papers.arxiv_2305_17568.empiricalShadowReward`,
  `Papers.arxiv_2305_17568.empiricalDualGrad`,
  `Papers.arxiv_2305_17568.trajPolicyGradTerm`,
  `Papers.arxiv_2305_17568.empiricalPolicyGrad`: empirical trajectory and batch estimators from
  Algorithm 1.
* `Papers.arxiv_2305_17568.prob_empiricalMean_hilbert_norm_sq_le`: McDiarmid-based
  high-probability squared-norm concentration for empirical means of bounded Hilbert-space-valued
  observables on finite probability spaces.
* `Papers.arxiv_2305_17568.estimatorEps1`, `Papers.arxiv_2305_17568.estimatorEps2`,
  `Papers.arxiv_2305_17568.estimatorEps3`, `Papers.arxiv_2305_17568.estimatorEpsMu`,
  `Papers.arxiv_2305_17568.estimatorEpsTheta`: error quantities in Proposition G.1.
* `Papers.arxiv_2305_17568.prop_estimators_of_evalEvent`,
  `Papers.arxiv_2305_17568.prop_estimators`: Proposition G.1 bounding all five estimators
  simultaneously with probability at least $1 - 2n\delta_0$.
* `Papers.arxiv_2305_17568.estimator_exact_setting_error`: Remark G.2 showing zero dual-gradient
  error and policy-gradient squared error at most $n \epsilon_3$ in the exact setting.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`:
- Appendix D (`Algorithm 1` / `app/appendix2.tex`):
  `trajLocalOccupancy`, `empiricalLocalOccupancy`, `empiricalShadowReward`, `empiricalDualGrad`,
  `trajPolicyGradTerm`, `empiricalPolicyGrad`.
- Appendix G (`Proposition G.1` / `app/appendix4.tex:6–30`):
  `estimatorEps1`–`estimatorEpsTheta`, `prop_estimators_of_evalEvent`, `prop_estimators`.
- Appendix G (`Remarks G.2–G.3` / `app/appendix4.tex:33–43`):
  `estimator_exact_setting_error`.

## Formalization Notes

- In `app/appendix4.tex` line 385, the concentration step cites `[kohler2017sub, Lemma 18]` with
  tail $\exp(-(2 + (1 - \gamma)^2 \epsilon B) / 8)$, which evaluates to $\exp(-1 / 4) < 1$ at
  $\epsilon = 0$ and is therefore false as written at small $\epsilon$; the desired bound at
  $\epsilon = (2 - 8 \log \delta_0) / ((1 - \gamma)^2 B)$ for $\delta_0 \in (0, 1)$ is
  nevertheless valid and proved here directly from McDiarmid's inequality
  (`prob_empiricalMean_hilbert_norm_sq_le`).
- In `app/appendix4.tex` line 492, the $\mathcal{T}_1$ step writes
  $\|\widetilde{Q}_{g_j}^t - \widehat{Q}_{g_j}^{\pi_{\theta^t}}\|_2$ as a typographical slip for
  the $\ell_\infty$ norm $\|\cdot\|_\infty$.
- In `app/appendix4.tex` line 9, the concatenation notation writes
  $\{\widetilde{\nabla}_\mu \mathcal{L}(\theta^t, \mu^t)\}_{\in \mathcal{N}}$ as a typographical
  slip for $\{\widetilde{\nabla}_{\mu_i} \mathcal{L}(\theta^t, \mu^t)\}_{i \in \mathcal{N}}$.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

/-! ### 1. Empirical Estimators of Algorithm 1 -/

section EmpiricalEstimators

variable {n : ℕ} {Θ S A : Fin n → Type*}

/-- Single-trajectory empirical local occupancy measure
$\lambda_i(\tau) = \sum_{k=0}^{H-1} \gamma^k \mathbbm{1}_i(s_i^k, a_i^k)$ from Algorithm 1. -/
def trajLocalOccupancy (i : Fin n) (γ : ℝ) {H : ℕ}
    (τ : Fin H → GlobalState S × GlobalAction A) : S i × A i → ℝ :=
  fun p ↦ ∑ k : Fin H,
    @ite ℝ ((τ k).1 i = p.1 ∧ (τ k).2 i = p.2) (Classical.propDecidable _) (γ ^ (k : ℕ)) 0

/-- Definitional unfolding of `trajLocalOccupancy`. -/
theorem trajLocalOccupancy_def (i : Fin n) (γ : ℝ) {H : ℕ}
    (τ : Fin H → GlobalState S × GlobalAction A) :
    trajLocalOccupancy i γ τ = fun p ↦ ∑ k : Fin H,
      @ite ℝ ((τ k).1 i = p.1 ∧ (τ k).2 i = p.2) (Classical.propDecidable _) (γ ^ (k : ℕ)) 0 :=
  (rfl)

/-- Pointwise nonnegativity of `trajLocalOccupancy` when `0 ≤ γ`. -/
theorem trajLocalOccupancy_nonneg (i : Fin n) {γ : ℝ} (hγ : 0 ≤ γ) {H : ℕ}
    (τ : Fin H → GlobalState S × GlobalAction A) (p : S i × A i) :
    0 ≤ trajLocalOccupancy i γ τ p := by
  rw [trajLocalOccupancy_def]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs; exacts [pow_nonneg hγ _, le_rfl]

private theorem sum_fin_pow_le_inv_one_sub {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (H : ℕ) :
    ∑ k : Fin H, γ ^ (k : ℕ) ≤ (1 - γ)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ γ ^ k), geom_sum_eq hγ₁.ne]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hγH : 0 ≤ γ ^ H := pow_nonneg hγ₀ H
  have heq : (γ ^ H - 1) / (γ - 1) = (1 - γ ^ H) * (1 - γ)⁻¹ := by
    have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
    field_simp [h1γ.ne', hγ1]; ring
  rw [heq]; nlinarith [inv_nonneg.mpr h1γ.le]

/-- Total mass of `trajLocalOccupancy` equals $\sum_{k=0}^{H-1} \gamma^k$. -/
theorem sum_trajLocalOccupancy (i : Fin n) [Fintype (S i)] [Fintype (A i)] (γ : ℝ) {H : ℕ}
    (τ : Fin H → GlobalState S × GlobalAction A) :
    ∑ p : S i × A i, trajLocalOccupancy i γ τ p = ∑ k : Fin H, γ ^ (k : ℕ) := by
  classical
  simp only [trajLocalOccupancy_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrew : ∀ p : S i × A i,
      @ite ℝ ((τ k).1 i = p.1 ∧ (τ k).2 i = p.2) (Classical.propDecidable _) (γ ^ (k : ℕ)) 0 =
        if p = ((τ k).1 i, (τ k).2 i) then γ ^ (k : ℕ) else 0 := fun p ↦
    ite_congr (propext ⟨fun h ↦ Prod.ext h.1.symm h.2.symm,
      fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp [hrew]

/-- Upper bound $\sum_{s_i, a_i} \lambda_i(\tau)(s_i, a_i) \le (1 - \gamma)^{-1}$ for
`0 ≤ γ < 1`. -/
theorem sum_trajLocalOccupancy_le (i : Fin n) [Fintype (S i)] [Fintype (A i)] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) :
    ∑ p : S i × A i, trajLocalOccupancy i γ τ p ≤ (1 - γ)⁻¹ :=
  (sum_trajLocalOccupancy i γ τ).trans_le (sum_fin_pow_le_inv_one_sub hγ₀ hγ₁ H)

/-- Every single-trajectory empirical local occupancy lies in `localOccupancySubsimplex`. -/
theorem trajLocalOccupancy_mem_localOccupancySubsimplex (i : Fin n) [Fintype (S i)]
    [Fintype (A i)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {H : ℕ}
    (τ : Fin H → GlobalState S × GlobalAction A) :
    trajLocalOccupancy i γ τ ∈ localOccupancySubsimplex (S i) (A i) γ :=
  mem_localOccupancySubsimplex_iff.mpr
    ⟨trajLocalOccupancy_nonneg i hγ₀ τ, sum_trajLocalOccupancy_le i hγ₀ hγ₁ τ⟩

/-- $\ell_2$-norm bound $\|\lambda_i(\tau)\|_2 \le (1 - \gamma)^{-1}$ for `0 ≤ γ < 1`. -/
theorem localOccL2Norm_trajLocalOccupancy_le (i : Fin n) [Fintype (S i)] [Fintype (A i)] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) :
    localOccL2Norm (trajLocalOccupancy i γ τ) ≤ (1 - γ)⁻¹ := by
  rw [localOccL2Norm_def]
  exact (Real.sqrt_le_sqrt (sum_sq_le_of_mem_localOccupancySubsimplex hγ₁
    (trajLocalOccupancy_mem_localOccupancySubsimplex i hγ₀ hγ₁ τ))).trans_eq
    (Real.sqrt_sq (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)))

/-- Batch-averaged empirical local occupancy measure
$\widetilde{\lambda}_i^t = \frac{1}{B} \sum_{\tau \in \mathcal{B}_i^t} \lambda_i(\tau)$. -/
def empiricalLocalOccupancy (i : Fin n) (γ : ℝ) {B H : ℕ}
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) : S i × A i → ℝ :=
  fun p ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, trajLocalOccupancy i γ (batch b) p

/-- Definitional unfolding of `empiricalLocalOccupancy`. -/
theorem empiricalLocalOccupancy_def (i : Fin n) (γ : ℝ) {B H : ℕ}
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    empiricalLocalOccupancy i γ batch =
      fun p ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, trajLocalOccupancy i γ (batch b) p := (rfl)

/-- Every batch-averaged empirical local occupancy lies in `localOccupancySubsimplex` when
`0 < B` and `0 ≤ γ < 1`. -/
theorem empiricalLocalOccupancy_mem_localOccupancySubsimplex (i : Fin n) [Fintype (S i)]
    [Fintype (A i)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {B H : ℕ} (hB : 0 < B)
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    empiricalLocalOccupancy i γ batch ∈ localOccupancySubsimplex (S i) (A i) γ := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  refine mem_localOccupancySubsimplex_iff.mpr ⟨fun p ↦ mul_nonneg (inv_nonneg.mpr hBpos.le)
    (Finset.sum_nonneg fun b _ ↦ trajLocalOccupancy_nonneg i hγ₀ (batch b) p), ?_⟩
  simp only [empiricalLocalOccupancy_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun b _ ↦ sum_trajLocalOccupancy_le i hγ₀ hγ₁ (batch b))
    (inv_nonneg.mpr hBpos.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hBpos.ne']

/-- Empirical shadow reward
$\widetilde{r}_{u_i}^t = \nabla_{\lambda_i} u_i(\widetilde{\lambda}_i^t)$ from Algorithm 1 Line 5.
-/
def empiricalShadowReward (i : Fin n) (u : (S i × A i → ℝ) → ℝ) (γ : ℝ) {B H : ℕ}
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) : S i × A i → ℝ :=
  eucGrad u (empiricalLocalOccupancy i γ batch)

/-- Definitional unfolding of `empiricalShadowReward`. -/
theorem empiricalShadowReward_def (i : Fin n) (u : (S i × A i → ℝ) → ℝ) (γ : ℝ) {B H : ℕ}
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    empiricalShadowReward i u γ batch = eucGrad u (empiricalLocalOccupancy i γ batch) := (rfl)

/-- Empirical dual gradient estimator
$\widetilde{\nabla}_\mu \mathcal{L}(\theta^t, \mu^t) = (g_i(\widetilde{\lambda}_i^t) / n)_i$
from Algorithm 1 Line 7. -/
def empiricalDualGrad (prob : SafeMARLProblem n S A) (γ : ℝ) {B H : ℕ}
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (1 / (n : ℝ)) * prob.g i (empiricalLocalOccupancy i γ batch)

/-- Definitional unfolding of `empiricalDualGrad`. -/
theorem empiricalDualGrad_def (prob : SafeMARLProblem n S A) (γ : ℝ) {B H : ℕ}
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    empiricalDualGrad prob γ batch =
      WithLp.toLp 2 fun i ↦ (1 / (n : ℝ)) * prob.g i (empiricalLocalOccupancy i γ batch) := (rfl)

/-- Coordinatewise evaluation of `empiricalDualGrad`. -/
@[simp] theorem empiricalDualGrad_apply (prob : SafeMARLProblem n S A) (γ : ℝ) {B H : ℕ}
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) (i : Fin n) :
    empiricalDualGrad prob γ batch i =
      (1 / (n : ℝ)) * prob.g i (empiricalLocalOccupancy i γ batch) := (rfl)

section PolicyGradEstimators

variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Single-trajectory policy gradient estimator term $\mathcal{G}_i(\tau)$ from Algorithm 1 Line
8 evaluated with truncated Q-function tables `Qf` and `Qg`. -/
def trajPolicyGradTerm (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) : Θ i :=
  ∑ k : Fin H, (mdp.discount ^ (k : ℕ)) • (((1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
    (Qf j (projState _ (τ k).1, projAction _ (τ k).2) +
      μ j * Qg j (projState _ (τ k).1, projAction _ (τ k).2))) •
    localScore π i (θ i) (τ k).1 ((τ k).2 i))

/-- Definitional unfolding of `trajPolicyGradTerm`. -/
theorem trajPolicyGradTerm_def (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A)
    (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) :
    trajPolicyGradTerm mdp π κ θ μ Qf Qg i τ =
      ∑ k : Fin H, (mdp.discount ^ (k : ℕ)) • (((1 / (n : ℝ)) *
        ∑ j ∈ kHopNeighbors mdp.graph κ i, (Qf j (projState _ (τ k).1, projAction _ (τ k).2) +
          μ j * Qg j (projState _ (τ k).1, projAction _ (τ k).2))) •
        localScore π i (θ i) (τ k).1 ((τ k).2 i)) := by rfl

/-- Concatenated batch empirical policy gradient estimator
$\widetilde{\nabla}_\theta \mathcal{L}(\theta^t, \mu^{t+1})$ from Algorithm 1 Line 8. -/
def empiricalPolicyGrad (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    {B H : ℕ} (batch : Fin B → Fin H → GlobalState S × GlobalAction A) : GlobalParam Θ :=
  WithLp.toLp 2 fun i ↦
    (B : ℝ)⁻¹ • ∑ b : Fin B, trajPolicyGradTerm mdp π κ θ μ Qf Qg i (batch b)

/-- Definitional unfolding of `empiricalPolicyGrad`. -/
theorem empiricalPolicyGrad_def (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A)
    (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    {B H : ℕ} (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    empiricalPolicyGrad mdp π κ θ μ Qf Qg batch = WithLp.toLp 2 fun i ↦
      (B : ℝ)⁻¹ • ∑ b : Fin B, trajPolicyGradTerm mdp π κ θ μ Qf Qg i (batch b) := by rfl

/-- Coordinatewise evaluation of `empiricalPolicyGrad`. -/
@[simp] theorem empiricalPolicyGrad_apply (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    {B H : ℕ} (batch : Fin B → Fin H → GlobalState S × GlobalAction A) (i : Fin n) :
    empiricalPolicyGrad mdp π κ θ μ Qf Qg batch i =
      (B : ℝ)⁻¹ • ∑ b : Fin B, trajPolicyGradTerm mdp π κ θ μ Qf Qg i (batch b) := by rfl

end PolicyGradEstimators

end EmpiricalEstimators

/-! ### 2. Hilbert-Space Empirical Mean Concentration via McDiarmid -/

section HilbertConcentration

private theorem integral_pi_pmf_eq_sum {Ω₀ : Type*} [Fintype Ω₀] [MeasurableSpace Ω₀]
    [MeasurableSingletonClass Ω₀] (μ₀ : PMF Ω₀) (B : ℕ) (f : (Fin B → Ω₀) → ℝ) :
    ∫ x, f x ∂Measure.pi (fun _ : Fin B ↦ μ₀.toMeasure) =
      ∑ x : Fin B → Ω₀, (∏ b : Fin B, (μ₀ (x b)).toReal) * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsing : ({x} : Set (Fin B → Ω₀)) = Set.univ.pi fun b : Fin B ↦ {x b} := by
    ext y; simp [funext_iff]
  rw [smul_eq_mul, Measure.real, hsing, Measure.pi_pi]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [ENNReal.toReal_prod]

private theorem sum_fin_split_single {Ω₀ : Type*} [Fintype Ω₀] {B : ℕ} (b₁ : Fin B)
    (F : Ω₀ → ({b : Fin B // b ≠ b₁} → Ω₀) → ℝ) :
    (∑ x : Fin B → Ω₀, F (x b₁) (fun b ↦ x b.1)) =
      ∑ τ : Ω₀, ∑ xRest : ({b : Fin B // b ≠ b₁} → Ω₀), F τ xRest := by
  classical
  let e : (Fin B → Ω₀) ≃ Ω₀ × ({b : Fin B // b ≠ b₁} → Ω₀) :=
    { toFun := fun x ↦ (x b₁, fun b ↦ x b.1)
      invFun := fun p b ↦ if hb : b = b₁ then p.1 else p.2 ⟨b, hb⟩
      left_inv := fun x ↦ by
        ext b; dsimp; split_ifs with hb
        · subst hb; rfl
        · rfl
      right_inv := fun ⟨τ, xr⟩ ↦ Prod.ext (by simp) (by ext b; simp [b.2]) }
  rw [Fintype.sum_equiv e (fun x ↦ F (x b₁) (fun b ↦ x b.1)) (fun p ↦ F p.1 p.2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]

private theorem prod_fin_split_single {Ω₀ : Type*} (μ₀ : PMF Ω₀) {B : ℕ} (b₁ : Fin B)
    (x : Fin B → Ω₀) :
    (∏ b : Fin B, (μ₀ (x b)).toReal) =
      (μ₀ (x b₁)).toReal * ∏ b : {b : Fin B // b ≠ b₁}, (μ₀ (x b.1)).toReal := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ (μ₀ (x b)).toReal) (Finset.mem_univ b₁)]
  congr 1
  exact Finset.prod_bij (fun b hb ↦ ⟨b, (Finset.mem_erase.mp hb).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

private theorem integral_empiricalMean_norm_le {E Ω₀ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    (μ₀ : PMF Ω₀) {B : ℕ} (hB : 0 < B) (φ : Ω₀ → E) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ τ, ‖φ τ‖ ≤ M) :
    ∫ x, ‖((B : ℝ)⁻¹ • ∑ b : Fin B, φ (x b)) - ∑ τ : Ω₀, (μ₀ τ).toReal • φ τ‖
        ∂Measure.pi (fun _ : Fin B ↦ μ₀.toMeasure) ≤ M / Real.sqrt (B : ℝ) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  let Eφ : E := ∑ τ : Ω₀, (μ₀ τ).toReal • φ τ
  let ψ : Ω₀ → E := fun τ ↦ φ τ - Eφ
  let g : (Fin B → Ω₀) → ℝ := fun x ↦ ‖((B : ℝ)⁻¹ • ∑ b : Fin B, φ (x b)) - Eφ‖
  let w : (Fin B → Ω₀) → ℝ := fun x ↦ ∏ b : Fin B, (μ₀ (x b)).toReal
  have hw_nn : ∀ x, 0 ≤ w x := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∑ x : Fin B → Ω₀, w x = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin B) (τ : Ω₀) ↦ (μ₀ τ).toReal)]
    simp [PMF.sum_toReal_eq_one]
  have hmean : ∑ τ : Ω₀, (μ₀ τ).toReal • ψ τ = 0 := by
    simp only [ψ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, PMF.sum_toReal_eq_one,
      one_smul, Eφ, sub_self]
  have hvar : ∑ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2 ≤ M ^ 2 := by
    have hterm : ∀ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2 = (μ₀ τ).toReal * ‖φ τ‖ ^ 2 -
        2 * ⟪(μ₀ τ).toReal • φ τ, Eφ⟫_ℝ + (μ₀ τ).toReal * ‖Eφ‖ ^ 2 := fun τ ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    have hexp : ∑ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2 =
        (∑ τ : Ω₀, (μ₀ τ).toReal * ‖φ τ‖ ^ 2) - ‖Eφ‖ ^ 2 := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      change (∑ τ : Ω₀, (μ₀ τ).toReal * ‖φ τ‖ ^ 2) - 2 * ⟪Eφ, Eφ⟫_ℝ + ‖Eφ‖ ^ 2 = _
      rw [real_inner_self_eq_norm_sq]; ring
    have hsum_le : ∑ τ : Ω₀, (μ₀ τ).toReal * ‖φ τ‖ ^ 2 ≤ M ^ 2 := by
      calc ∑ τ : Ω₀, (μ₀ τ).toReal * ‖φ τ‖ ^ 2 ≤ ∑ τ : Ω₀, (μ₀ τ).toReal * M ^ 2 :=
            Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [norm_nonneg (φ τ)]) (hφ τ)) ENNReal.toReal_nonneg
        _ = M ^ 2 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    linarith [sq_nonneg ‖Eφ‖]
  have hsec : ∑ x : Fin B → Ω₀, w x * (g x) ^ 2 ≤ M ^ 2 / (B : ℝ) := by
    have hdiff : ∀ x : Fin B → Ω₀, w x * (g x) ^ 2 = ((B : ℝ)⁻¹) ^ 2 *
        (w x * ∑ b₁ : Fin B, ∑ b₂ : Fin B, ⟪ψ (x b₁), ψ (x b₂)⟫_ℝ) := fun x ↦ by
      have hcent : ((B : ℝ)⁻¹ • ∑ b : Fin B, φ (x b)) - Eφ = (B : ℝ)⁻¹ • ∑ b : Fin B, ψ (x b) := by
        simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ B Eφ, smul_smul, inv_mul_cancel₀ hBpos.ne', one_smul]
      change w x * ‖((B : ℝ)⁻¹ • ∑ b : Fin B, φ (x b)) - Eφ‖ ^ 2 = _
      rw [hcent, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le), mul_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]; ring
    have hcross : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ →
        ∑ x : Fin B → Ω₀, w x * ⟪ψ (x b₁), ψ (x b₂)⟫_ℝ = 0 := fun b₁ b₂ hne ↦ by
      have hrew : ∀ x : Fin B → Ω₀, w x * ⟪ψ (x b₁), ψ (x b₂)⟫_ℝ =
          (∏ b : {b : Fin B // b ≠ b₁}, (μ₀ (x b.1)).toReal) *
            ⟪(μ₀ (x b₁)).toReal • ψ (x b₁), ψ (x b₂)⟫_ℝ := fun x ↦ by
        dsimp only [w]; rw [prod_fin_split_single μ₀ b₁ x, real_inner_smul_left]; ring
      simp_rw [hrew]
      rw [sum_fin_split_single b₁ (fun τ xRest ↦
        (∏ b : {b : Fin B // b ≠ b₁}, (μ₀ (xRest b)).toReal) *
          ⟪(μ₀ τ).toReal • ψ τ, ψ (xRest ⟨b₂, hne.symm⟩)⟫_ℝ), Finset.sum_comm]
      refine Finset.sum_eq_zero fun xRest _ ↦ ?_
      rw [← Finset.mul_sum, ← sum_inner, hmean, inner_zero_left, mul_zero]
    have hdiag : ∀ b₁ : Fin B, ∑ x : Fin B → Ω₀, w x * ⟪ψ (x b₁), ψ (x b₁)⟫_ℝ =
        ∑ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2 := fun b₁ ↦ by
      have hrew : ∀ x : Fin B → Ω₀, w x * ⟪ψ (x b₁), ψ (x b₁)⟫_ℝ =
          ((μ₀ (x b₁)).toReal * ‖ψ (x b₁)‖ ^ 2) *
            ∏ b : {b : Fin B // b ≠ b₁}, (μ₀ (x b.1)).toReal := fun x ↦ by
        dsimp only [w]; rw [prod_fin_split_single μ₀ b₁ x, real_inner_self_eq_norm_sq]; ring
      simp_rw [hrew]
      rw [sum_fin_split_single b₁ (fun τ xRest ↦
        ((μ₀ τ).toReal * ‖ψ τ‖ ^ 2) * ∏ b : {b : Fin B // b ≠ b₁}, (μ₀ (xRest b)).toReal)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.mul_sum, ← Fintype.prod_sum
        (fun (_ : {b : Fin B // b ≠ b₁}) (τ' : Ω₀) ↦ (μ₀ τ').toReal)]
      simp [PMF.sum_toReal_eq_one]
    have hinner : ∑ x : Fin B → Ω₀, w x * ∑ b₁ : Fin B, ∑ b₂ : Fin B, ⟪ψ (x b₁), ψ (x b₂)⟫_ℝ =
        (B : ℝ) * ∑ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2 := by
      calc ∑ x : Fin B → Ω₀, w x * ∑ b₁ : Fin B, ∑ b₂ : Fin B, ⟪ψ (x b₁), ψ (x b₂)⟫_ℝ
          = ∑ x : Fin B → Ω₀, ∑ b₁ : Fin B, ∑ b₂ : Fin B, w x * ⟪ψ (x b₁), ψ (x b₂)⟫_ℝ :=
            Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum]
        _ = ∑ b₁ : Fin B, ∑ b₂ : Fin B, ∑ x : Fin B → Ω₀, w x * ⟪ψ (x b₁), ψ (x b₂)⟫_ℝ := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ _b₁ : Fin B, ∑ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2 :=
            Finset.sum_congr rfl fun b₁ _ ↦ by
              rw [Finset.sum_eq_single b₁ (fun b₂ _ hb₂ ↦ hcross b₁ b₂ hb₂.symm)
                (fun h ↦ absurd (Finset.mem_univ b₁) h), hdiag b₁]
        _ = (B : ℝ) * ∑ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_eq : ∑ x : Fin B → Ω₀, w x * (g x) ^ 2 =
        ((B : ℝ)⁻¹) ^ 2 * ((B : ℝ) * ∑ τ : Ω₀, (μ₀ τ).toReal * ‖ψ τ‖ ^ 2) := by
      simp_rw [hdiff, ← Finset.mul_sum, hinner]
    rw [hsum_eq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar hBpos.le)
      (sq_nonneg _)).trans_eq ?_
    field_simp [hBpos.ne']
  have hsq : (∑ x : Fin B → Ω₀, w x * g x) ^ 2 ≤ ∑ x : Fin B → Ω₀, w x * (g x) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin B → Ω₀))
      (fun x ↦ Real.sqrt (w x)) (fun x ↦ Real.sqrt (w x) * g x)
    have h1 : ∑ x : Fin B → Ω₀, Real.sqrt (w x) * (Real.sqrt (w x) * g x) =
        ∑ x : Fin B → Ω₀, w x * g x := Finset.sum_congr rfl fun x _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn x)]
    have h2 : ∑ x : Fin B → Ω₀, (Real.sqrt (w x)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_nn _), hw_sum]
    have h3 : ∑ x : Fin B → Ω₀, (Real.sqrt (w x) * g x) ^ 2 =
        ∑ x : Fin B → Ω₀, w x * (g x) ^ 2 := Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hw_nn x)]
    rw [h1, h2, one_mul, h3] at hcs; exact hcs
  rw [integral_pi_pmf_eq_sum]
  change ∑ x : Fin B → Ω₀, w x * g x ≤ M / Real.sqrt (B : ℝ)
  have hle : (∑ x : Fin B → Ω₀, w x * g x) ^ 2 ≤ (M / Real.sqrt (B : ℝ)) ^ 2 :=
    hsq.trans (hsec.trans_eq (by rw [div_pow, Real.sq_sqrt hBpos.le]))
  have hnn₁ : 0 ≤ ∑ x : Fin B → Ω₀, w x * g x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw_nn x) (norm_nonneg _)
  have hnn₂ : 0 ≤ M / Real.sqrt (B : ℝ) := div_nonneg hM (Real.sqrt_nonneg _)
  nlinarith

/-- High-probability squared-norm concentration for empirical means of bounded
Hilbert-space-valued observables on a finite probability space, proved via McDiarmid's
bounded-differences inequality. This replaces the faulty `[kohler2017sub, Lemma 18]` tail cited in
`app/appendix4.tex:385` while delivering the exact threshold `(2 - 8 * Real.log δ₀) * M ^ 2 / B`
used in Proposition G.1. -/
theorem prob_empiricalMean_hilbert_norm_sq_le {E Ω₀ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    (μ₀ : PMF Ω₀) {B : ℕ} (hB : 0 < B) (φ : Ω₀ → E) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ τ, ‖φ τ‖ ≤ M) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) :
    let P_B : Measure (Fin B → Ω₀) := Measure.pi (fun _ : Fin B ↦ μ₀.toMeasure)
    let Eφ : E := ∑ τ : Ω₀, (μ₀ τ).toReal • φ τ
    1 - δ₀ ≤ P_B.real { batch : Fin B → Ω₀ |
      ‖((B : ℝ)⁻¹ • ∑ b : Fin B, φ (batch b)) - Eφ‖ ^ 2 ≤
        (2 - 8 * Real.log δ₀) * M ^ 2 / (B : ℝ) } := by
  intro P_B Eφ
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hlog : Real.log δ₀ < 0 := Real.log_neg hδ₀_pos hδ₀_lt
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hzero : ∀ τ : Ω₀, φ τ = 0 := fun τ ↦ norm_le_zero_iff.mp (hφ τ)
    have hEφ : Eφ = 0 := Finset.sum_eq_zero fun τ _ ↦ by rw [hzero τ, smul_zero]
    have huniv : { batch : Fin B → Ω₀ | ‖((B : ℝ)⁻¹ • ∑ b : Fin B, φ (batch b)) - Eφ‖ ^ 2 ≤
        (2 - 8 * Real.log δ₀) * 0 ^ 2 / (B : ℝ) } = Set.univ := by
      ext batch; simp [hzero, hEφ]
    rw [huniv, probReal_univ]; linarith
  · let g : (Fin B → Ω₀) → ℝ := fun x ↦ ‖((B : ℝ)⁻¹ • ∑ b : Fin B, φ (x b)) - Eφ‖
    have hg_bd : HasBoundedDifferences g (fun _ : Fin B ↦ 2 * M / (B : ℝ)) := by
      rw [hasBoundedDifferences_iff]; intro b x x' hxx'
      have hsub : (((B : ℝ)⁻¹ • ∑ j : Fin B, φ (x j)) - Eφ) -
          (((B : ℝ)⁻¹ • ∑ j : Fin B, φ (x' j)) - Eφ) = (B : ℝ)⁻¹ • (φ (x b) - φ (x' b)) := by
        rw [sub_sub_sub_cancel_right, ← smul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_eq_single b (fun j _ hj ↦ by rw [hxx' j hj, sub_self])
          (fun h ↦ absurd (Finset.mem_univ b) h)
      calc |g x - g x'| ≤ ‖(((B : ℝ)⁻¹ • ∑ j : Fin B, φ (x j)) - Eφ) -
            (((B : ℝ)⁻¹ • ∑ j : Fin B, φ (x' j)) - Eφ)‖ := abs_norm_sub_norm_le _ _
        _ = (B : ℝ)⁻¹ * ‖φ (x b) - φ (x' b)‖ := by
            rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le)]
        _ ≤ (B : ℝ)⁻¹ * (M + M) := mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (hφ _) (hφ _))) (inv_nonneg.mpr hBpos.le)
        _ = 2 * M / (B : ℝ) := by ring
    let ε : ℝ := M * Real.sqrt (-2 * Real.log δ₀ / (B : ℝ))
    have harg : 0 ≤ -2 * Real.log δ₀ / (B : ℝ) := div_nonneg (by linarith) hBpos.le
    have htail := hg_bd.measureReal_sub_integral_ge_le (fun _ : Fin B ↦ μ₀.toMeasure)
      Measurable.of_discrete (ε := ε) (mul_nonneg hMpos.le (Real.sqrt_nonneg _))
    have hexp_eq : -2 * ε ^ 2 / ∑ _b : Fin B, (2 * M / (B : ℝ)) ^ 2 = Real.log δ₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [ε]; rw [mul_pow, Real.sq_sqrt harg]; field_simp [hBpos.ne', hMpos.ne']
    rw [hexp_eq, Real.exp_log hδ₀_pos] at htail
    let Bad : Set (Fin B → Ω₀) := { x : Fin B → Ω₀ | ε ≤ g x - ∫ y, g y ∂P_B }
    have hsub : Badᶜ ⊆ { batch : Fin B → Ω₀ |
        ‖((B : ℝ)⁻¹ • ∑ b : Fin B, φ (batch b)) - Eφ‖ ^ 2 ≤
          (2 - 8 * Real.log δ₀) * M ^ 2 / (B : ℝ) } := fun x hx ↦ by
      have hlt : g x - ∫ y, g y ∂P_B < ε := lt_of_not_ge hx
      have hint := integral_empiricalMean_norm_le μ₀ hB φ hMpos.le hφ
      have hgx : g x ≤ M / Real.sqrt (B : ℝ) + ε := by linarith
      have hsq1 : (g x) ^ 2 ≤ (M / Real.sqrt (B : ℝ) + ε) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (((B : ℝ)⁻¹ • ∑ b : Fin B, φ (x b)) - Eφ)]) hgx
      have hsq2 : (M / Real.sqrt (B : ℝ) + ε) ^ 2 ≤
          2 * (M / Real.sqrt (B : ℝ)) ^ 2 + 2 * ε ^ 2 := by
        nlinarith [sq_nonneg (M / Real.sqrt (B : ℝ) - ε)]
      have hcalc : 2 * (M / Real.sqrt (B : ℝ)) ^ 2 + 2 * ε ^ 2 =
          (2 - 4 * Real.log δ₀) * M ^ 2 / (B : ℝ) := by
        dsimp only [ε]; rw [div_pow, Real.sq_sqrt hBpos.le, mul_pow, Real.sq_sqrt harg]
        field_simp [hBpos.ne']; ring
      have hstep : (2 - 4 * Real.log δ₀) * M ^ 2 / (B : ℝ) ≤
          (2 - 8 * Real.log δ₀) * M ^ 2 / (B : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg M]) hBpos.le
      exact hsq1.trans (hsq2.trans (hcalc.le.trans hstep))
    have hcomp : P_B.real Badᶜ = 1 - P_B.real Bad := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    calc 1 - δ₀ ≤ 1 - P_B.real Bad := by linarith
      _ = P_B.real Badᶜ := hcomp.symm
      _ ≤ P_B.real _ := measureReal_mono hsub

end HilbertConcentration

/-! ### 3. Proposition G.1 Error Quantities and Simultaneous Bounds -/

section PropositionD1

variable {n : ℕ} {Θ S A : Fin n → Type*}

/-- Occupancy estimation error quantity $\epsilon_1(\delta_0)$:
$\epsilon_1(\delta_0) \coloneqq \sqrt{\frac{4 + 2\gamma^{2H} B - 16 \log \delta_0}
{(1 - \gamma)^2 B}}$. -/
def estimatorEps1 (γ δ₀ : ℝ) (B H : ℕ) : ℝ :=
  Real.sqrt ((4 + 2 * γ ^ (2 * H) * (B : ℝ) - 16 * Real.log δ₀) / ((1 - γ) ^ 2 * (B : ℝ)))

/-- Definitional unfolding of `estimatorEps1`. -/
theorem estimatorEps1_def (γ δ₀ : ℝ) (B H : ℕ) :
    estimatorEps1 γ δ₀ B H =
      Real.sqrt ((4 + 2 * γ ^ (2 * H) * (B : ℝ) - 16 * Real.log δ₀) / ((1 - γ) ^ 2 * (B : ℝ))) :=
  (rfl)

/-- Nonnegativity of `estimatorEps1`. -/
theorem estimatorEps1_nonneg (γ δ₀ : ℝ) (B H : ℕ) : 0 ≤ estimatorEps1 γ δ₀ B H :=
  Real.sqrt_nonneg _

/-- Policy-gradient sampling/Q-estimation error quantity $\epsilon_2(\delta_0)$. -/
def estimatorEps2 (L_lam M_r M_π μBar γ ε₀ δ₀ : ℝ) (B H : ℕ) : ℝ :=
  4 * ((1 + μBar) * M_r * M_π / (1 - γ) ^ 2) ^ 2 *
    (((1 - γ) * ε₀ + L_lam * estimatorEps1 γ δ₀ B H / M_r) ^ 2 +
      (2 - 8 * Real.log δ₀) / (B : ℝ) + γ ^ (2 * H))

/-- Definitional unfolding of `estimatorEps2`. -/
theorem estimatorEps2_def (L_lam M_r M_π μBar γ ε₀ δ₀ : ℝ) (B H : ℕ) :
    estimatorEps2 L_lam M_r M_π μBar γ ε₀ δ₀ B H =
      4 * ((1 + μBar) * M_r * M_π / (1 - γ) ^ 2) ^ 2 *
        (((1 - γ) * ε₀ + L_lam * estimatorEps1 γ δ₀ B H / M_r) ^ 2 +
          (2 - 8 * Real.log δ₀) / (B : ℝ) + γ ^ (2 * H)) := by rfl

/-- Policy-gradient truncation error quantity $\epsilon_3$:
$\epsilon_3 \coloneqq 4 \left(\frac{(1 + \overline{\mu}) M_\pi \cdot \mathrm{qErr}}
{1 - \gamma}\right)^2$. -/
def estimatorEps3 (M_π μBar γ qErr : ℝ) : ℝ :=
  4 * ((1 + μBar) * M_π * qErr / (1 - γ)) ^ 2

/-- Definitional unfolding of `estimatorEps3`. -/
theorem estimatorEps3_def (M_π μBar γ qErr : ℝ) :
    estimatorEps3 M_π μBar γ qErr = 4 * ((1 + μBar) * M_π * qErr / (1 - γ)) ^ 2 := by rfl

/-- Dual gradient squared-error quantity
$\epsilon_\mu \coloneqq (M_r \epsilon_1(\delta_0))^2 / n$. -/
def estimatorEpsMu (M_r γ δ₀ : ℝ) (n B H : ℕ) : ℝ :=
  (M_r * estimatorEps1 γ δ₀ B H) ^ 2 / (n : ℝ)

/-- Definitional unfolding of `estimatorEpsMu`. -/
theorem estimatorEpsMu_def (M_r γ δ₀ : ℝ) (n B H : ℕ) :
    estimatorEpsMu M_r γ δ₀ n B H = (M_r * estimatorEps1 γ δ₀ B H) ^ 2 / (n : ℝ) := by rfl

/-- Policy gradient squared-error quantity
$\epsilon_\theta \coloneqq \left(\sum_i |\mathcal{N}_i^\kappa|^2 / n^2\right)\epsilon_2(\delta_0)
+ n \epsilon_3$. -/
def estimatorEpsTheta [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (L_lam M_r M_π μBar ε₀ δ₀ qErr : ℝ) (B H : ℕ) : ℝ :=
  (∑ i : Fin n, ((kHopNeighbors mdp.graph κ i).card : ℝ) ^ 2 / (n : ℝ) ^ 2) *
      estimatorEps2 L_lam M_r M_π μBar mdp.discount ε₀ δ₀ B H +
    (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr

/-- Definitional unfolding of `estimatorEpsTheta`. -/
theorem estimatorEpsTheta_def [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (L_lam M_r M_π μBar ε₀ δ₀ qErr : ℝ) (B H : ℕ) :
    estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₀ qErr B H =
      (∑ i : Fin n, ((kHopNeighbors mdp.graph κ i).card : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          estimatorEps2 L_lam M_r M_π μBar mdp.discount ε₀ δ₀ B H +
        (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr := by rfl

section Helpers

variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

private theorem abs_sub_le_mul_localOccL2Norm_of_subsimplex {Si Ai : Type*} [Fintype Si]
    [Fintype Ai] {γ M_r : ℝ} {u : (Si × Ai → ℝ) → ℝ}
    (hdiff : ∀ lam ∈ localOccupancySubsimplex Si Ai γ, DifferentiableAt ℝ u lam)
    (hgrad : ∀ lam ∈ localOccupancySubsimplex Si Ai γ, localOccL2Norm (eucGrad u lam) ≤ M_r)
    {lam₁ lam₂ : Si × Ai → ℝ} (h₁ : lam₁ ∈ localOccupancySubsimplex Si Ai γ)
    (h₂ : lam₂ ∈ localOccupancySubsimplex Si Ai γ) :
    |u lam₁ - u lam₂| ≤ M_r * localOccL2Norm (lam₁ - lam₂) := by
  let seg : ℝ → (Si × Ai → ℝ) := fun t ↦ lam₂ + t • (lam₁ - lam₂)
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ localOccupancySubsimplex Si Ai γ := by
    intro t ⟨ht0, ht1⟩
    have heq : seg t = (1 - t) • lam₂ + t • lam₁ := by
      ext p; simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [heq]; exact convex_localOccupancySubsimplex Si Ai γ h₂ h₁ (sub_nonneg.mpr ht1) ht0 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t' ↦ u (seg t')) (fderiv ℝ u (seg t) (lam₁ - lam₂)) (Set.Icc 0 1) t :=
    fun t ht ↦ ((hdiff _ (hseg_mem t ht)).hasFDerivAt.comp_hasDerivAt t (by
      simpa [seg] using
        ((hasDerivAt_id t).smul_const (lam₁ - lam₂)).const_add lam₂)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (seg t) (lam₁ - lam₂)‖ ≤ M_r * localOccL2Norm (lam₁ - lam₂) := fun t ht ↦ by
    rw [Real.norm_eq_abs, fderiv_eq_sum_eucGrad_mul]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Si × Ai))
      (fun p ↦ eucGrad u (seg t) p) (fun p ↦ (lam₁ - lam₂) p)
    rw [← localOccL2Norm_sq, ← localOccL2Norm_sq, ← mul_pow, ← sq_abs] at hsq
    have hcs : |∑ p : Si × Ai, eucGrad u (seg t) p * (lam₁ - lam₂) p| ≤
        localOccL2Norm (eucGrad u (seg t)) * localOccL2Norm (lam₁ - lam₂) := by
      nlinarith [abs_nonneg (∑ p : Si × Ai, eucGrad u (seg t) p * (lam₁ - lam₂) p),
        mul_nonneg (localOccL2Norm_nonneg (eucGrad u (seg t)))
          (localOccL2Norm_nonneg (lam₁ - lam₂))]
    exact hcs.trans (mul_le_mul_of_nonneg_right (hgrad _ (hseg_mem t ht)) (localOccL2Norm_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h1s : seg 1 = lam₁ := by simp [seg]
  have h0s : seg 0 = lam₂ := by simp [seg]
  rw [h1s, h0s, Real.norm_eq_abs] at hmvt; simpa using hmvt

private theorem norm_sq_add_four_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have htri : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a + b + c + d)]) htri
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

private theorem localOccL2Norm_eq_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    localOccL2Norm v = ‖WithLp.toLp 2 v‖ := by
  rw [localOccL2Norm_def, PiLp.norm_eq_of_L2]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private def occIndicator (i : Fin n) (sa : GlobalState S × GlobalAction A) :
    EuclideanSpace ℝ (S i × A i) :=
  WithLp.toLp 2 fun p : S i × A i ↦
    @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) 1 0

private theorem norm_occIndicator_le_one (i : Fin n) (sa : GlobalState S × GlobalAction A) :
    ‖occIndicator i sa‖ ≤ 1 := by
  classical
  have hsq : ‖occIndicator i sa‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hrew : ∀ p : S i × A i,
        ‖(occIndicator i sa).ofLp p‖ ^ 2 = if p = (sa.1 i, sa.2 i) then (1 : ℝ) else 0 := fun p ↦ by
      have hp : (sa.1 i = p.1 ∧ sa.2 i = p.2) ↔ p = (sa.1 i, sa.2 i) :=
        ⟨fun h ↦ Prod.ext h.1.symm h.2.symm,
          fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩
      change ‖@ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) 1 0‖ ^ 2 = _
      rw [ite_congr (propext hp) (fun _ ↦ rfl) (fun _ ↦ rfl)]; split_ifs <;> norm_num
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  nlinarith [norm_nonneg (occIndicator i sa)]

omit [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] in
private theorem sum_occIndicator_eq_trajLocalOccupancy (i : Fin n) (γ : ℝ) {H : ℕ}
    (τ : Fin H → GlobalState S × GlobalAction A) :
    (∑ k : Fin H, (γ ^ (k : ℕ)) • occIndicator i (τ k)) =
      WithLp.toLp 2 (trajLocalOccupancy i γ τ) := by
  ext p; rw [WithLp.ofLp_sum, Finset.sum_apply, trajLocalOccupancy_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (γ ^ (k : ℕ)) *
      @ite ℝ ((τ k).1 i = p.1 ∧ (τ k).2 i = p.2) (Classical.propDecidable _) 1 0 =
    @ite ℝ ((τ k).1 i = p.1 ∧ (τ k).2 i = p.2) (Classical.propDecidable _) (γ ^ (k : ℕ)) 0
  split_ifs <;> ring

private theorem prob_empiricalLocalOccupancy_le [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n)
    {B H : ℕ} (hB : 0 < B) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) :
    let μ₀ := ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist (globalPolicy π) H
    let P_B : Measure (Fin B → Fin H → GlobalState S × GlobalAction A) :=
      Measure.pi (fun _ : Fin B ↦ μ₀.toMeasure)
    1 - δ₀ ≤ P_B.real { batch | localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
        fun p ↦ localOccupancy mdp π i p.1 p.2) ≤ estimatorEps1 mdp.discount δ₀ B H } := by
  intro μ₀ P_B
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  let Φ : (Fin H → GlobalState S × GlobalAction A) → EuclideanSpace ℝ (S i × A i) :=
    fun τ ↦ WithLp.toLp 2 (trajLocalOccupancy i mdp.discount τ)
  let EΦ : EuclideanSpace ℝ (S i × A i) := ∑ τ, (μ₀ τ).toReal • Φ τ
  let lamStar : EuclideanSpace ℝ (S i × A i) :=
    WithLp.toLp 2 (fun p ↦ localOccupancy mdp π i p.1 p.2)
  have hΦ_bdd : ∀ τ, ‖Φ τ‖ ≤ (1 - mdp.discount)⁻¹ := fun τ ↦ by
    rw [← localOccL2Norm_eq_norm_toLp]
    exact localOccL2Norm_trajLocalOccupancy_le i mdp.discount_nonneg mdp.discount_lt_one τ
  have hbias : ‖EΦ - lamStar‖ ≤ mdp.discount ^ H / (1 - mdp.discount) := by
    have h1 := ProbabilityTheory.norm_sum_trajectoryPMF_sub_sum_policyOccupancyFlow_le
      mdp.globalTransition mdp.initDist mdp.discount_nonneg mdp.discount_lt_one
      (globalPolicy π) H (norm_occIndicator_le_one i)
    have hE : (∑ τ : Fin H → GlobalState S × GlobalAction A,
        (μ₀ τ).toReal • ∑ k : Fin H, (mdp.discount ^ (k : ℕ)) • occIndicator i (τ k)) = EΦ :=
      Finset.sum_congr rfl fun τ _ ↦ by rw [sum_occIndicator_eq_trajLocalOccupancy]
    have hL : (∑ sa : GlobalState S × GlobalAction A,
        ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
          mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal) (globalPolicy π) sa •
            occIndicator i sa) = lamStar := by
      ext p; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [← globalOccupancy_def]
      dsimp only [lamStar]; rw [localOccupancy_def]; refine Finset.sum_congr rfl fun sa _ ↦ ?_
      change globalOccupancy mdp π sa *
          @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) 1 0 =
        @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _)
          (globalOccupancy mdp π sa) 0
      split_ifs <;> ring
    rw [hE, hL, one_mul] at h1; exact h1
  have hconc := prob_empiricalMean_hilbert_norm_sq_le μ₀ hB Φ
    (inv_nonneg.mpr h1γ.le) hΦ_bdd hδ₀_pos hδ₀_lt
  refine hconc.trans (measureReal_mono fun batch hbatch ↦ ?_)
  rw [Set.mem_ofPred_eq] at hbatch ⊢
  have hdiff_norm : localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
      fun p ↦ localOccupancy mdp π i p.1 p.2) =
      ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ := by
    rw [localOccL2Norm_eq_norm_toLp]; congr 1; ext p
    simp only [Φ, empiricalLocalOccupancy_def, lamStar, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [hdiff_norm, estimatorEps1_def]
  have htri : ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ ^ 2 ≤
      2 * ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ‖ ^ 2 + 2 * ‖EΦ - lamStar‖ ^ 2 := by
    have h1 : ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ ≤
        ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ‖ + ‖EΦ - lamStar‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ) (EΦ - lamStar)
    have hsq := sq_le_sq'
      (by linarith [norm_nonneg (((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar)]) h1
    nlinarith [sq_nonneg (‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ‖ - ‖EΦ - lamStar‖)]
  have hbias_sq : ‖EΦ - lamStar‖ ^ 2 ≤ (mdp.discount ^ H / (1 - mdp.discount)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (EΦ - lamStar)]) hbias
  refine Real.le_sqrt_of_sq_le ((by linarith [hbatch, hbias_sq] :
    ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ ^ 2 ≤
      2 * ((2 - 8 * Real.log δ₀) * ((1 - mdp.discount)⁻¹) ^ 2 / (B : ℝ)) +
        2 * (mdp.discount ^ H / (1 - mdp.discount)) ^ 2).trans_eq ?_)
  have hpow : (mdp.discount ^ H) ^ 2 = mdp.discount ^ (2 * H) := by rw [← pow_mul, mul_comm H 2]
  rw [div_pow, hpow]; field_simp [h1γ.ne', hBpos.ne']; ring

section PolicyGradHelpers

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

private theorem abs_kHopQAvg_le (s : Finset (Fin n)) (μ : Fin n → ℝ) (f g : Fin n → ℝ)
    {μBar B_Q : ℝ} (hB_Q : 0 ≤ B_Q) (hμ : ∀ j, |μ j| ≤ μBar)
    (hf : ∀ j, |f j| ≤ B_Q) (hg : ∀ j, |g j| ≤ B_Q) :
    |(1 / (n : ℝ)) * ∑ j ∈ s, (f j + μ j * g j)| ≤
      (s.card : ℝ) * (1 + μBar) * B_Q / (n : ℝ) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum : |∑ j ∈ s, (f j + μ j * g j)| ≤ (s.card : ℝ) * ((1 + μBar) * B_Q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    nlinarith [hf j, hg j, hμ j, abs_nonneg (μ j)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_; ring

private theorem norm_trajPolicyGradTerm_sub_le (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf₁ Qg₁ Qf₂ Qg₂ : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A)
    {M_π μBar ΔQ : ℝ} (hM_π : 0 ≤ M_π) (hμBar : 0 ≤ μBar) (hΔQ : 0 ≤ ΔQ)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hμ : ∀ j, |μ j| ≤ μBar)
    (hQf : ∀ j p, |Qf₁ j p - Qf₂ j p| ≤ ΔQ) (hQg : ∀ j p, |Qg₁ j p - Qg₂ j p| ≤ ΔQ) :
    ‖trajPolicyGradTerm mdp π κ θ μ Qf₁ Qg₁ i τ -
        trajPolicyGradTerm mdp π κ θ μ Qf₂ Qg₂ i τ‖ ≤
      ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
        ((n : ℝ) * (1 - mdp.discount)) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  rw [trajPolicyGradTerm_def, trajPolicyGradTerm_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin H, ‖_‖
      ≤ ∑ k : Fin H, mdp.discount ^ (k : ℕ) *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * ΔQ / (n : ℝ) * M_π) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← smul_sub, ← sub_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (pow_nonneg mdp.discount_nonneg _), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg mdp.discount_nonneg _)
        have hrew : (1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              (Qf₁ j (projState _ (τ k).1, projAction _ (τ k).2) +
                μ j * Qg₁ j (projState _ (τ k).1, projAction _ (τ k).2)) -
            (1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              (Qf₂ j (projState _ (τ k).1, projAction _ (τ k).2) +
                μ j * Qg₂ j (projState _ (τ k).1, projAction _ (τ k).2)) =
            (1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              ((Qf₁ j (projState _ (τ k).1, projAction _ (τ k).2) -
                  Qf₂ j (projState _ (τ k).1, projAction _ (τ k).2)) +
                μ j * (Qg₁ j (projState _ (τ k).1, projAction _ (τ k).2) -
                  Qg₂ j (projState _ (τ k).1, projAction _ (τ k).2))) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrew]
        exact mul_le_mul (abs_kHopQAvg_le _ μ _ _ hΔQ hμ (fun j ↦ hQf j _) (fun j ↦ hQg j _))
          (hscore (τ k).1 ((τ k).2 i)) (norm_nonneg _) (by positivity)
    _ = (∑ k : Fin H, mdp.discount ^ (k : ℕ)) *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * ΔQ / (n : ℝ) * M_π) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - mdp.discount)⁻¹ *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * ΔQ / (n : ℝ) * M_π) :=
        mul_le_mul_of_nonneg_right
          (sum_fin_pow_le_inv_one_sub mdp.discount_nonneg mdp.discount_lt_one H) (by positivity)
    _ = ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
          ((n : ℝ) * (1 - mdp.discount)) := by field_simp [hn.ne', h1γ.ne']

private theorem norm_trajPolicyGradTerm_le (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A)
    {M_π μBar B_Q : ℝ} (hM_π : 0 ≤ M_π) (hμBar : 0 ≤ μBar) (hB_Q : 0 ≤ B_Q)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hμ : ∀ j, |μ j| ≤ μBar)
    (hQf : ∀ j p, |Qf j p| ≤ B_Q) (hQg : ∀ j p, |Qg j p| ≤ B_Q) :
    ‖trajPolicyGradTerm mdp π κ θ μ Qf Qg i τ‖ ≤
      ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * B_Q /
        ((n : ℝ) * (1 - mdp.discount)) := by
  have hzero : trajPolicyGradTerm mdp π κ θ μ (fun _ _ ↦ 0) (fun _ _ ↦ 0) i τ = 0 := by
    rw [trajPolicyGradTerm_def]; simp
  simpa [hzero] using norm_trajPolicyGradTerm_sub_le mdp π κ θ μ Qf Qg
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) i τ hM_π hμBar hB_Q hscore hμ
    (fun j p ↦ by simpa using hQf j p) (fun j p ↦ by simpa using hQg j p)

private theorem norm_sum_trajPolicyGradTerm_sub_truncatedPolicyGrad_le
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (i : Fin n) (H : ℕ)
    {M_r M_π μBar : ℝ} (hMr : 0 ≤ M_r) (hμBar : 0 ≤ μBar)
    (hf : ∀ j p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hg : ∀ j p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hμ : ∀ j, |μ j| ≤ μBar) :
    let μ₀ := ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
      (globalPolicy (evalParamPolicy π θ)) H
    let Qf : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j p ↦ truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
    let Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j p ↦ truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
    ‖(∑ τ : Fin H → GlobalState S × GlobalAction A,
        (μ₀ τ).toReal • trajPolicyGradTerm mdp π κ θ μ Qf Qg i τ) -
      truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i‖ ≤
      mdp.discount ^ H * ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
        ((n : ℝ) * (1 - mdp.discount) ^ 2) := by
  intro μ₀ Qf Qg
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  let vec : GlobalState S × GlobalAction A → Θ i := fun sa ↦ ((1 / (n : ℝ)) *
      ∑ j ∈ kHopNeighbors mdp.graph κ i, (Qf j (projState _ sa.1, projAction _ sa.2) +
        μ j * Qg j (projState _ sa.1, projAction _ sa.2))) • localScore π i (θ i) sa.1 (sa.2 i)
  have hvec_bdd : ∀ sa : GlobalState S × GlobalAction A,
      ‖vec sa‖ ≤ ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
        ((n : ℝ) * (1 - mdp.discount)) := fun sa ↦ by
    dsimp only [vec]; rw [norm_smul, Real.norm_eq_abs]
    have hq := abs_kHopQAvg_le (kHopNeighbors mdp.graph κ i) μ
      (fun j ↦ Qf j (projState _ sa.1, projAction _ sa.2))
      (fun j ↦ Qg j (projState _ sa.1, projAction _ sa.2)) (div_nonneg hMr h1γ.le) hμ
      (fun j ↦ abs_truncatedShadowQValue_le j (prob.f j) mdp κ _ sBar aBar (hf j) _ _)
      (fun j ↦ abs_truncatedShadowQValue_le j (prob.g j) mdp κ _ sBar aBar (hg j) _ _)
    exact (mul_le_mul hq (hscore sa.1 (sa.2 i)) (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hn.ne', h1γ.ne'])
  have htrunc := ProbabilityTheory.norm_sum_trajectoryPMF_sub_sum_policyOccupancyFlow_le
    mdp.globalTransition mdp.initDist mdp.discount_nonneg mdp.discount_lt_one
    (globalPolicy (evalParamPolicy π θ)) H hvec_bdd
  have hlim : (∑ sa : GlobalState S × GlobalAction A,
      ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
        mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal)
        (globalPolicy (evalParamPolicy π θ)) sa • vec sa) =
      truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i := by
    rw [truncatedPolicyGrad_def, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hoc := globalOccupancy_eq_discountedStateOccupancy_mul mdp (evalParamPolicy π θ) (s, a)
    have hocc : ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
        mdp.discount_lt_one (fun s' ↦ (mdp.initDist s').toReal)
        (globalPolicy (evalParamPolicy π θ)) (s, a) =
        (1 - mdp.discount)⁻¹ * (discountedStateOccupancy mdp (evalParamPolicy π θ) s *
          (globalPolicy (evalParamPolicy π θ) s a).toReal) := by
      rw [← globalOccupancy_def]; have hmul := congrArg ((1 - mdp.discount)⁻¹ * ·) hoc
      dsimp at hmul; rwa [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at hmul
    dsimp only [vec, Qf, Qg]; simp only [smul_smul]; congr 1; rw [hocc]; ring
  rw [hlim] at htrunc; exact htrunc.trans_eq (by field_simp [hn.ne', h1γ.ne'])

private theorem kHop_grad_norm_bound_eq (c u Mπ Mr n d : ℝ) :
    c * (1 + u) * Mπ * (Mr / d) / (n * d) = c * (1 + u) * Mr * Mπ / (n * d ^ 2) := by
  rw [← mul_div_assoc, div_div]; congr 1 <;> ring

private theorem estimatorEps2_combine_eq (c u Mr Mπ L_lam ε₀ ε₁ γ qErr t n B : ℝ) (H : ℕ)
    (hn : n ≠ 0) (h1γ : 1 - γ ≠ 0) (hMr : Mr ≠ 0) (hB : B ≠ 0) :
    4 * ((c * (1 + u) * Mπ * (Mr * ε₀ + L_lam * ε₁ / (1 - γ)) / (n * (1 - γ))) ^ 2 +
        t * (c * (1 + u) * Mr * Mπ / (n * (1 - γ) ^ 2)) ^ 2 / B +
        (γ ^ H * c * (1 + u) * Mr * Mπ / (n * (1 - γ) ^ 2)) ^ 2 +
        ((1 + u) * Mπ * qErr / (1 - γ)) ^ 2) =
      c ^ 2 / n ^ 2 * (4 * ((1 + u) * Mr * Mπ / (1 - γ) ^ 2) ^ 2 *
        (((1 - γ) * ε₀ + L_lam * ε₁ / Mr) ^ 2 + t / B + γ ^ (2 * H))) +
        4 * ((1 + u) * Mπ * qErr / (1 - γ)) ^ 2 := by
  have hpow : γ ^ (2 * H) = (γ ^ H) ^ 2 := by rw [mul_comm 2 H, pow_mul]
  rw [hpow]; field_simp [hn, h1γ, hMr, hB]

private theorem norm_empiricalPolicyGrad_sub_le (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf₁ Qg₁ Qf₂ Qg₂ : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    {B H : ℕ} (hB : 0 < B) (batch : Fin B → Fin H → GlobalState S × GlobalAction A)
    (i : Fin n) {M_π μBar ΔQ : ℝ} (hM_π : 0 ≤ M_π) (hμBar : 0 ≤ μBar) (hΔQ : 0 ≤ ΔQ)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hμ : ∀ j, |μ j| ≤ μBar)
    (hQf : ∀ j p, |Qf₁ j p - Qf₂ j p| ≤ ΔQ) (hQg : ∀ j p, |Qg₁ j p - Qg₂ j p| ≤ ΔQ) :
    ‖empiricalPolicyGrad mdp π κ θ μ Qf₁ Qg₁ batch i -
        empiricalPolicyGrad mdp π κ θ μ Qf₂ Qg₂ batch i‖ ≤
      ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
        ((n : ℝ) * (1 - mdp.discount)) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [empiricalPolicyGrad_apply, empiricalPolicyGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
    norm_trajPolicyGradTerm_sub_le mdp π κ θ μ Qf₁ Qg₁ Qf₂ Qg₂ i (batch b) hM_π hμBar hΔQ hscore
      hμ hQf hQg)) (inv_nonneg.mpr hBpos.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hBpos.ne']

end PolicyGradHelpers

end Helpers

section MainProposition

variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
variable [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
variable [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- **Proposition G.1 for a fixed Q-evaluation horizon `K_eval`**:
given an almost-sure `ε₀`-accurate truncated Q-function evaluator `evalQ` at horizon `K_eval`, all
five empirical estimator bounds (`app/appendix4.tex:13–18`) hold simultaneously with joint
probability at least `1 - 2 * n * δ₀`. -/
theorem prop_estimators_of_evalEvent
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ M_r μBar ε₀ δ₀ qErr : ℝ}
    {B H K_eval : ℕ} (hn : 0 < n) (hB : 0 < B) (hε₀ : 0 < ε₀)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / (2 * (n : ℝ))) (hqErr : 0 ≤ qErr)
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hMr_pos : 0 < M_r)
    (hMr : ∀ (i : Fin n) (lam : S i × A i → ℝ),
      lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount →
        localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_r ∧
          localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_r)
    {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet)
    (μ μNext : EuclideanSpace ℝ (Fin n)) (hμNext : μNext ∈ dualBox n μBar)
    {Ω : Type*} [MeasurableSpace Ω] (P_q : Measure Ω) [IsProbabilityMeasure P_q]
    (evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    (haeQ : ∀ᵐ ω ∂P_q, ∀ θ' ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
      ‖evalQ ω i θ' r K_eval -
        fun p ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ') i κ r sBar aBar p.1 p.2‖ ≤
        ‖r‖ * ε₀)
    (hq_f : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.f j) qErr)
    (hq_g : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.g j) qErr) :
    let P_B : Measure (Fin B → Fin H → GlobalState S × GlobalAction A) :=
      Measure.pi fun _ : Fin B ↦
        (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
          (globalPolicy (evalParamPolicy π θ)) H).toMeasure
    1 - 2 * (n : ℝ) * δ₀ ≤ (P_q.prod P_B).real
      { z : Ω × (Fin B → Fin H → GlobalState S × GlobalAction A) |
        (∀ i : Fin n,
          localOccL2Norm (empiricalLocalOccupancy i mdp.discount z.2 -
            fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) ≤
            estimatorEps1 mdp.discount δ₀ B H) ∧
        (∀ i : Fin n,
          ‖empiricalShadowReward i (prob.f i) mdp.discount z.2 -
            shadowReward i (prob.f i) mdp (evalParamPolicy π θ)‖ ≤
              L_lam * estimatorEps1 mdp.discount δ₀ B H ∧
          ‖empiricalShadowReward i (prob.g i) mdp.discount z.2 -
            shadowReward i (prob.g i) mdp (evalParamPolicy π θ)‖ ≤
              L_lam * estimatorEps1 mdp.discount δ₀ B H) ∧
        (∀ i : Fin n,
          ‖evalQ z.1 i θ (empiricalShadowReward i (prob.f i) mdp.discount z.2) K_eval -
            fun p ↦ truncatedShadowQValue i (prob.f i) mdp κ (evalParamPolicy π θ)
              sBar aBar p.1 p.2‖ ≤
              M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount) ∧
          ‖evalQ z.1 i θ (empiricalShadowReward i (prob.g i) mdp.discount z.2) K_eval -
            fun p ↦ truncatedShadowQValue i (prob.g i) mdp κ (evalParamPolicy π θ)
              sBar aBar p.1 p.2‖ ≤
              M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount)) ∧
        ‖empiricalDualGrad prob mdp.discount z.2 -
          gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
            prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ‖ ^ 2 ≤
            estimatorEpsMu M_r mdp.discount δ₀ n B H ∧
        ‖empiricalPolicyGrad mdp π κ θ μNext.ofLp
            (fun j ↦ evalQ z.1 j θ (empiricalShadowReward j (prob.f j) mdp.discount z.2) K_eval)
            (fun j ↦ evalQ z.1 j θ (empiricalShadowReward j (prob.g j) mdp.discount z.2) K_eval)
            z.2 -
          gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ‖ ^ 2 ≤
            estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₀ qErr B H } := by
  intro P_B
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hδ₀_lt_one : δ₀ < 1 :=
    hδ₀_lt.trans_le (div_le_one_of_le₀ (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
      (by positivity))
  have hμBar : 0 ≤ μBar := by have h0 := mem_dualBox_iff.mp hμNext ⟨0, hn⟩; linarith
  have hμNext_abs : ∀ j : Fin n, |μNext.ofLp j| ≤ μBar := fun j ↦ by
    have hj := mem_dualBox_iff.mp hμNext j
    change |μNext j| ≤ μBar; rw [abs_of_nonneg hj.1]; exact hj.2
  obtain ⟨hL_pos, hutil_all⟩ := (hasUtilityLipschitzGrad_iff mdp prob L_lam).mp hutil
  obtain ⟨hM_π_pos, _, hpol_at, _⟩ :=
    (hasBoundedScoreAndSmoothUtilities_iff mdp prob π ThetaSet M_π L_θ).mp hpol
  obtain ⟨hscore_all, _, _⟩ := hpol_at θ hθ
  have hMr_f_ex : ∀ j p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ) p| ≤ M_r :=
    fun j p ↦ by
      rw [shadowReward_def]
      exact (abs_apply_le_localOccL2Norm _ p).trans
        (hMr j _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).1
  have hMr_g_ex : ∀ j p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ) p| ≤ M_r :=
    fun j p ↦ by
      rw [shadowReward_def]
      exact (abs_apply_le_localOccL2Norm _ p).trans
        (hMr j _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).2
  let μ₀ := ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
    (globalPolicy (evalParamPolicy π θ)) H
  let Qhat_f : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
    fun j p ↦ truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
  let Qhat_g : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
    fun j p ↦ truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
  let Good₁ : Fin n → Set (Fin B → Fin H → GlobalState S × GlobalAction A) := fun i ↦
    { batch | localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
      fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) ≤
      estimatorEps1 mdp.discount δ₀ B H }
  let M_G : Fin n → ℝ := fun i ↦
    ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
      ((n : ℝ) * (1 - mdp.discount) ^ 2)
  let EL : ∀ i : Fin n, Θ i := fun i ↦
    ∑ τ : Fin H → GlobalState S × GlobalAction A,
      (μ₀ τ).toReal • trajPolicyGradTerm mdp π κ θ μNext.ofLp Qhat_f Qhat_g i τ
  let Good₂ : Fin n → Set (Fin B → Fin H → GlobalState S × GlobalAction A) := fun i ↦
    { batch | ‖empiricalPolicyGrad mdp π κ θ μNext.ofLp Qhat_f Qhat_g batch i - EL i‖ ^ 2 ≤
      (2 - 8 * Real.log δ₀) * (M_G i) ^ 2 / (B : ℝ) }
  have hBad₁ : ∀ i : Fin n, P_B.real (Good₁ i)ᶜ ≤ δ₀ := fun i ↦ by
    have h1 := prob_empiricalLocalOccupancy_le mdp (evalParamPolicy π θ) i (H := H) hB hδ₀_pos
      hδ₀_lt_one
    have hcomp : P_B.real (Good₁ i)ᶜ = 1 - P_B.real (Good₁ i) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    dsimp only [Good₁] at hcomp; linarith
  have hBad₂ : ∀ i : Fin n, P_B.real (Good₂ i)ᶜ ≤ δ₀ := fun i ↦ by
    have hterm_bdd : ∀ τ : Fin H → GlobalState S × GlobalAction A,
        ‖trajPolicyGradTerm mdp π κ θ μNext.ofLp Qhat_f Qhat_g i τ‖ ≤ M_G i := fun τ ↦
      (norm_trajPolicyGradTerm_le mdp π κ θ μNext.ofLp Qhat_f Qhat_g i τ hM_π_pos.le hμBar
        (div_nonneg hMr_pos.le h1γ.le) (fun s ai ↦ (hscore_all i s ai).2.2) hμNext_abs
        (fun j p ↦ abs_truncatedShadowQValue_le j (prob.f j) mdp κ _ sBar aBar (hMr_f_ex j)
          p.1 p.2)
        (fun j p ↦ abs_truncatedShadowQValue_le j (prob.g j) mdp κ _ sBar aBar (hMr_g_ex j)
          p.1 p.2)).trans_eq (kHop_grad_norm_bound_eq _ μBar M_π M_r (n : ℝ) (1 - mdp.discount))
    have h2 := prob_empiricalMean_hilbert_norm_sq_le μ₀ hB
      (trajPolicyGradTerm mdp π κ θ μNext.ofLp Qhat_f Qhat_g i)
      (M := M_G i) (by positivity) hterm_bdd hδ₀_pos hδ₀_lt_one
    have hsame : Good₂ i = { batch | ‖((B : ℝ)⁻¹ • ∑ b : Fin B,
        trajPolicyGradTerm mdp π κ θ μNext.ofLp Qhat_f Qhat_g i (batch b)) - EL i‖ ^ 2 ≤
        (2 - 8 * Real.log δ₀) * (M_G i) ^ 2 / (B : ℝ) } := rfl
    have hcomp : P_B.real (Good₂ i)ᶜ = 1 - P_B.real (Good₂ i) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    rw [hcomp, hsame]; linarith
  let BadBatch : Set (Fin B → Fin H → GlobalState S × GlobalAction A) :=
    ⋃ i : Fin n, ((Good₁ i)ᶜ ∪ (Good₂ i)ᶜ)
  have hGoodBatch : 1 - 2 * (n : ℝ) * δ₀ ≤ P_B.real BadBatchᶜ := by
    have hBad : P_B.real BadBatch ≤ 2 * (n : ℝ) * δ₀ :=
      (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ ↦
        (measureReal_union_le _ _).trans (add_le_add (hBad₁ i) (hBad₂ i))).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp haeQ)
  have hGoodQ_one : P_q.real Nᶜ = 1 := by
    rw [measureReal_compl hN_meas, probReal_univ, Measure.real, hN_zero, ENNReal.toReal_zero,
      sub_zero]
  have hprod_ge : 1 - 2 * (n : ℝ) * δ₀ ≤ (P_q.prod P_B).real (Nᶜ ×ˢ BadBatchᶜ) := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    change 1 - 2 * (n : ℝ) * δ₀ ≤ P_q.real Nᶜ * P_B.real BadBatchᶜ
    rw [hGoodQ_one, one_mul]; exact hGoodBatch
  refine hprod_ge.trans (measureReal_mono ?_)
  rintro ⟨ω, batch⟩ ⟨hω, hbatch⟩
  have hQω : ∀ θ' ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
      ‖evalQ ω i θ' r K_eval -
        fun p ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ') i κ r sBar aBar p.1 p.2‖ ≤
        ‖r‖ * ε₀ := by by_contra hnot; exact hω (hN_sub hnot)
  have h1 : ∀ i : Fin n, localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
      fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) ≤
      estimatorEps1 mdp.discount δ₀ B H := fun i ↦ by
    by_contra hnot; exact hbatch (Set.mem_iUnion.mpr ⟨i, Or.inl hnot⟩)
  have h2_conc : ∀ i : Fin n,
      ‖empiricalPolicyGrad mdp π κ θ μNext.ofLp Qhat_f Qhat_g batch i - EL i‖ ^ 2 ≤
        (2 - 8 * Real.log δ₀) * (M_G i) ^ 2 / (B : ℝ) := fun i ↦ by
    by_contra hnot; exact hbatch (Set.mem_iUnion.mpr ⟨i, Or.inr hnot⟩)
  have hemp_mem : ∀ i : Fin n, empiricalLocalOccupancy i mdp.discount batch ∈
      localOccupancySubsimplex (S i) (A i) mdp.discount := fun i ↦
    empiricalLocalOccupancy_mem_localOccupancySubsimplex i mdp.discount_nonneg mdp.discount_lt_one
      hB batch
  have h2 : ∀ i : Fin n,
      ‖empiricalShadowReward i (prob.f i) mdp.discount batch -
        shadowReward i (prob.f i) mdp (evalParamPolicy π θ)‖ ≤
          L_lam * estimatorEps1 mdp.discount δ₀ B H ∧
      ‖empiricalShadowReward i (prob.g i) mdp.discount batch -
        shadowReward i (prob.g i) mdp (evalParamPolicy π θ)‖ ≤
          L_lam * estimatorEps1 mdp.discount δ₀ B H := fun i ↦ by
    have hlip := (hutil_all i).2 _ (hemp_mem i) _
      (localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ) i)
    rw [empiricalShadowReward_def, empiricalShadowReward_def, shadowReward_def, shadowReward_def]
    exact ⟨hlip.1.trans (mul_le_mul_of_nonneg_left (h1 i) hL_pos.le),
      hlip.2.trans (mul_le_mul_of_nonneg_left (h1 i) hL_pos.le)⟩
  have h3 : ∀ i : Fin n,
      ‖evalQ ω i θ (empiricalShadowReward i (prob.f i) mdp.discount batch) K_eval - Qhat_f i‖ ≤
          M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount) ∧
      ‖evalQ ω i θ (empiricalShadowReward i (prob.g i) mdp.discount batch) K_eval - Qhat_g i‖ ≤
          M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount) := by
    have hq_aux : ∀ (i : Fin n) (u : (S i × A i → ℝ) → ℝ),
        localOccL2Norm (empiricalShadowReward i u mdp.discount batch) ≤ M_r →
        ‖empiricalShadowReward i u mdp.discount batch -
            shadowReward i u mdp (evalParamPolicy π θ)‖ ≤
          L_lam * estimatorEps1 mdp.discount δ₀ B H →
        ‖evalQ ω i θ (empiricalShadowReward i u mdp.discount batch) K_eval -
          fun p ↦ truncatedShadowQValue i u mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2‖ ≤
          M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount) := by
      intro i u hr_bdd hr_err
      let rHat := empiricalShadowReward i u mdp.discount batch
      let rStar := shadowReward i u mdp (evalParamPolicy π θ)
      let Qmid : SubState S (kHopNeighbors mdp.graph κ i) ×
          SubAction A (kHopNeighbors mdp.graph κ i) → ℝ :=
        fun p ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ rHat sBar aBar p.1 p.2
      let Qst : SubState S (kHopNeighbors mdp.graph κ i) ×
          SubAction A (kHopNeighbors mdp.graph κ i) → ℝ :=
        fun p ↦ truncatedShadowQValue i u mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
      have htri : ‖evalQ ω i θ rHat K_eval - Qst‖ ≤
          ‖evalQ ω i θ rHat K_eval - Qmid‖ + ‖Qmid - Qst‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (evalQ ω i θ rHat K_eval - Qmid) (Qmid - Qst)
      have ha : ‖evalQ ω i θ rHat K_eval - Qmid‖ ≤ M_r * ε₀ :=
        (hQω θ hθ i rHat).trans (mul_le_mul_of_nonneg_right
          ((pi_norm_le_localOccL2Norm rHat).trans hr_bdd) hε₀.le)
      have hε1 : 0 ≤ estimatorEps1 mdp.discount δ₀ B H := estimatorEps1_nonneg _ _ _ _
      have hb :
          ‖Qmid - Qst‖ ≤ L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have hsub_q : Qmid p - Qst p =
            truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ (rHat - rStar)
              sBar aBar p.1 p.2 := by
          dsimp only [Qmid, Qst]
          rw [truncatedLocalRewardQValue_def, truncatedLocalRewardQValue_def,
            truncatedShadowQValue_def, shadowQValue_def, localRewardQValue_sub]
        rw [hsub_q]
        exact abs_truncatedLocalRewardQValue_le mdp (evalParamPolicy π θ) i κ (rHat - rStar)
          (fun q ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (rHat - rStar) q).trans hr_err)
          sBar aBar p.1 p.2
      exact htri.trans (add_le_add ha hb)
    intro i
    exact ⟨hq_aux i (prob.f i) (by rw [empiricalShadowReward_def]; exact (hMr i _ (hemp_mem i)).1)
        (h2 i).1,
      hq_aux i (prob.g i) (by rw [empiricalShadowReward_def]; exact (hMr i _ (hemp_mem i)).2)
        (h2 i).2⟩
  have h4 : ‖empiricalDualGrad prob mdp.discount batch -
        gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
          prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ‖ ^ 2 ≤
        estimatorEpsMu M_r mdp.discount δ₀ n B H := by
    rw [PiLp.norm_sq_eq_of_L2, estimatorEpsMu_def]
    calc
      ∑ i : Fin n, ‖(empiricalDualGrad prob mdp.discount batch -
            gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
              prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, ((1 / (n : ℝ)) * (M_r * estimatorEps1 mdp.discount δ₀ B H)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ‖empiricalDualGrad prob mdp.discount batch i -
            gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
              prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ i‖ ^ 2 ≤ _
          rw [empiricalDualGrad_apply, gradient_lagrangianParam_dual_apply,
            SafeMARLProblem.constraintValue_def, Real.norm_eq_abs]
          have hrew : 1 / (n : ℝ) * prob.g i (empiricalLocalOccupancy i mdp.discount batch) -
              prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) / (n : ℝ) =
              1 / (n : ℝ) * (prob.g i (empiricalLocalOccupancy i mdp.discount batch) -
                prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)) := by ring
          rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
          have hg_lip := abs_sub_le_mul_localOccL2Norm_of_subsimplex
            (fun lam hlam ↦ ((hutil_all i).1 lam hlam).2) (fun lam hlam ↦ (hMr i lam hlam).2)
            (hemp_mem i) (localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ) i)
          have hε1 : 0 ≤ estimatorEps1 mdp.discount δ₀ B H := estimatorEps1_nonneg _ _ _ _
          have habs_le := mul_le_mul_of_nonneg_left
            (hg_lip.trans (mul_le_mul_of_nonneg_left (h1 i) hMr_pos.le))
            (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
          exact sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (by positivity)) habs_le
      _ = (M_r * estimatorEps1 mdp.discount δ₀ B H) ^ 2 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have h5 : ‖empiricalPolicyGrad mdp π κ θ μNext.ofLp
          (fun j ↦ evalQ ω j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval)
          (fun j ↦ evalQ ω j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval)
          batch -
        gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ‖ ^ 2 ≤
        estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₀ qErr B H := by
    let Qtilde_f : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j ↦ evalQ ω j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval
    let Qtilde_g : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j ↦ evalQ ω j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval
    let ΔQ : ℝ := M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount)
    have hΔQ_nn : 0 ≤ ΔQ := by
      dsimp only [ΔQ]; have := estimatorEps1_nonneg mdp.discount δ₀ B H; positivity
    rw [PiLp.norm_sq_eq_of_L2, estimatorEpsTheta_def]
    have hcoord : ∀ i : Fin n,
        ‖(empiricalPolicyGrad mdp π κ θ μNext.ofLp Qtilde_f Qtilde_g batch -
            gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ).ofLp i‖ ^
            2 ≤
          ((kHopNeighbors mdp.graph κ i).card : ℝ) ^ 2 / (n : ℝ) ^ 2 *
              estimatorEps2 L_lam M_r M_π μBar mdp.discount ε₀ δ₀ B H +
            estimatorEps3 M_π μBar mdp.discount qErr := fun i ↦ by
      let gTilde := empiricalPolicyGrad mdp π κ θ μNext.ofLp Qtilde_f Qtilde_g batch i
      let Li := empiricalPolicyGrad mdp π κ θ μNext.ofLp Qhat_f Qhat_g batch i
      let gHat := truncatedPolicyGrad mdp prob π κ θ μNext.ofLp sBar aBar i
      let gExact := gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ i
      have h4split : ‖gTilde - gExact‖ ^ 2 ≤
          4 * (‖gTilde - Li‖ ^ 2 + ‖Li - EL i‖ ^ 2 + ‖EL i - gHat‖ ^ 2 + ‖gHat - gExact‖ ^ 2) := by
        have hsp : gTilde - gExact =
            (gTilde - Li) + (Li - EL i) + (EL i - gHat) + (gHat - gExact) := by abel
        rw [hsp]; exact norm_sq_add_four_le _ _ _ _
      have hT1 : ‖gTilde - Li‖ ^ 2 ≤ (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) *
          M_π * ΔQ / ((n : ℝ) * (1 - mdp.discount))) ^ 2 := by
        have hb := norm_empiricalPolicyGrad_sub_le mdp π κ θ μNext.ofLp Qtilde_f Qtilde_g Qhat_f
          Qhat_g hB batch i hM_π_pos.le hμBar hΔQ_nn (fun s ai ↦ (hscore_all i s ai).2.2)
          hμNext_abs
          (fun j p ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Qtilde_f j - Qhat_f j) p).trans
            (h3 j).1)
          (fun j p ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Qtilde_g j - Qhat_g j) p).trans
            (h3 j).2)
        have hnn : 0 ≤ ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
            ((n : ℝ) * (1 - mdp.discount)) := by positivity
        exact sq_le_sq' (by linarith [norm_nonneg (gTilde - Li)]) hb
      have hT3 : ‖EL i - gHat‖ ^ 2 ≤ (mdp.discount ^ H * ((kHopNeighbors mdp.graph κ i).card : ℝ) *
          (1 + μBar) * M_r * M_π / ((n : ℝ) * (1 - mdp.discount) ^ 2)) ^ 2 := by
        have hdisc_pow : 0 ≤ mdp.discount ^ H := pow_nonneg mdp.discount_nonneg H
        exact sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (norm_nonneg _))
          (norm_sum_trajPolicyGradTerm_sub_truncatedPolicyGrad_le mdp prob π κ θ μNext.ofLp
            sBar aBar i H hMr_pos.le hμBar hMr_f_ex hMr_g_ex
            (fun s ai ↦ (hscore_all i s ai).2.2) hμNext_abs)
      have hT4 : ‖gHat - gExact‖ ^ 2 ≤ ((1 + μBar) * M_π * qErr / (1 - mdp.discount)) ^ 2 :=
        sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (norm_nonneg _))
          (norm_truncatedPolicyGrad_sub_le_of_decay mdp prob π κ θ μNext.ofLp sBar aBar i
            hμBar hqErr (fun j s aj ↦ (hscore_all j s aj).1) (fun j s aj ↦ (hscore_all j s aj).2.1)
            (fun j ↦ ((hutil_all j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).1)
            (fun j ↦ ((hutil_all j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).2)
            (fun s ai ↦ (hscore_all i s ai).2.2) hμNext_abs hq_f hq_g)
      change ‖gTilde - gExact‖ ^ 2 ≤ _
      refine (by linarith [h4split, hT1, h2_conc i, hT3, hT4] :
        ‖gTilde - gExact‖ ^ 2 ≤ 4 * ((((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) *
            M_π * ΔQ / ((n : ℝ) * (1 - mdp.discount))) ^ 2 +
          (2 - 8 * Real.log δ₀) * (M_G i) ^ 2 / (B : ℝ) +
          (mdp.discount ^ H * ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
            ((n : ℝ) * (1 - mdp.discount) ^ 2)) ^ 2 +
          ((1 + μBar) * M_π * qErr / (1 - mdp.discount)) ^ 2)).trans_eq ?_
      rw [estimatorEps2_def, estimatorEps3_def]; dsimp only [ΔQ, M_G]
      exact estimatorEps2_combine_eq _ μBar M_r M_π L_lam ε₀
        (estimatorEps1 mdp.discount δ₀ B H) mdp.discount qErr (2 - 8 * Real.log δ₀) (n : ℝ)
        (B : ℝ) H hn_pos.ne' h1γ.ne' hMr_pos.ne' hB_pos.ne'
    refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Proposition G.1** (`app/appendix4.tex:6–30`): under Assumptions 4.1, 4.2, and 4.5
(`HasUtilityLipschitzGrad`,
`HasBoundedScoreAndSmoothUtilities`, `HasQEstimationAccuracy`) and shadow-Q spatial decay
`HasShadowQDecay`, for every $\varepsilon_0 > 0$ and $\delta_0 \in (0, 1 / (2n))$, there exists a
Q-evaluation horizon $K_{\mathrm{eval}} \le C_Q / \varepsilon_0^2 + 1$ such that all five empirical
estimator bounds hold simultaneously with probability at least $1 - 2n\delta_0$. -/
theorem prop_estimators
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ M_r μBar ε₀ δ₀ qErr : ℝ}
    {B H : ℕ} (hn : 0 < n) (hB : 0 < B) (hε₀ : 0 < ε₀)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / (2 * (n : ℝ))) (hqErr : 0 ≤ qErr)
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hMr_pos : 0 < M_r)
    (hMr : ∀ (i : Fin n) (lam : S i × A i → ℝ),
      lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount →
        localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_r ∧
          localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_r)
    {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet)
    (μ μNext : EuclideanSpace ℝ (Fin n)) (hμNext : μNext ∈ dualBox n μBar)
    {Ω : Type*} [MeasurableSpace Ω] (P_q : Measure Ω) [IsProbabilityMeasure P_q]
    (evalQ : Ω → (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    (hQacc : HasQEstimationAccuracy P_q mdp π κ sBar aBar ThetaSet evalQ)
    (hq_f : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.f j) qErr)
    (hq_g : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.g j) qErr) :
    let P_B : Measure (Fin B → Fin H → GlobalState S × GlobalAction A) :=
      Measure.pi fun _ : Fin B ↦
        (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
          (globalPolicy (evalParamPolicy π θ)) H).toMeasure
    ∃ C_Q : ℝ, 0 < C_Q ∧ ∃ K_eval : ℕ, 1 ≤ K_eval ∧ (K_eval : ℝ) ≤ C_Q / ε₀ ^ 2 + 1 ∧
      1 - 2 * (n : ℝ) * δ₀ ≤ (P_q.prod P_B).real
        { z : Ω × (Fin B → Fin H → GlobalState S × GlobalAction A) |
          (∀ i : Fin n,
            localOccL2Norm (empiricalLocalOccupancy i mdp.discount z.2 -
              fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) ≤
              estimatorEps1 mdp.discount δ₀ B H) ∧
          (∀ i : Fin n,
            ‖empiricalShadowReward i (prob.f i) mdp.discount z.2 -
              shadowReward i (prob.f i) mdp (evalParamPolicy π θ)‖ ≤
                L_lam * estimatorEps1 mdp.discount δ₀ B H ∧
            ‖empiricalShadowReward i (prob.g i) mdp.discount z.2 -
              shadowReward i (prob.g i) mdp (evalParamPolicy π θ)‖ ≤
                L_lam * estimatorEps1 mdp.discount δ₀ B H) ∧
          (∀ i : Fin n,
            ‖evalQ z.1 i θ (empiricalShadowReward i (prob.f i) mdp.discount z.2) K_eval -
              fun p ↦ truncatedShadowQValue i (prob.f i) mdp κ (evalParamPolicy π θ)
                sBar aBar p.1 p.2‖ ≤
                M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount) ∧
            ‖evalQ z.1 i θ (empiricalShadowReward i (prob.g i) mdp.discount z.2) K_eval -
              fun p ↦ truncatedShadowQValue i (prob.g i) mdp κ (evalParamPolicy π θ)
                sBar aBar p.1 p.2‖ ≤
                M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₀ B H / (1 - mdp.discount)) ∧
          ‖empiricalDualGrad prob mdp.discount z.2 -
            gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
              prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ‖ ^ 2 ≤
              estimatorEpsMu M_r mdp.discount δ₀ n B H ∧
          ‖empiricalPolicyGrad mdp π κ θ μNext.ofLp
              (fun j ↦ evalQ z.1 j θ (empiricalShadowReward j (prob.f j) mdp.discount z.2) K_eval)
              (fun j ↦ evalQ z.1 j θ (empiricalShadowReward j (prob.g j) mdp.discount z.2) K_eval)
              z.2 -
            gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ‖ ^ 2 ≤
              estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₀ qErr B H } := by
  rw [hasQEstimationAccuracy_def] at hQacc
  rcases hQacc with ⟨C_Q, hCQ, hK⟩
  rcases hK ε₀ hε₀ with ⟨K_eval, hK1, hKle, haeQ⟩
  exact ⟨C_Q, hCQ, K_eval, hK1, hKle, prop_estimators_of_evalEvent mdp prob π κ sBar aBar
    hn hB hε₀ hδ₀_pos hδ₀_lt hqErr hutil hpol hMr_pos hMr hθ μ μNext hμNext P_q evalQ haeQ
    hq_f hq_g⟩

end MainProposition

end PropositionD1

/-! ### 4. Exact-Setting Error Bounds (Remarks G.2 & G.3) -/

section ExactSettingRemarks

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- **Remarks G.2 & G.3** (`app/appendix4.tex:33–43`): in the
exact setting where agents know their exact local occupancy measures, shadow Q-functions, and
truncated policy gradients, the dual gradient error vanishes ($\epsilon_\mu = 0$) and the
concatenated truncated policy gradient differs from $\nabla_\theta \mathcal{L}(\theta, \mu)$ in
squared $\ell_2$-norm by at most
$n \left(\frac{(1 + \overline{\mu}) M_\pi \cdot \mathrm{qErr}}{1 - \gamma}\right)^2 \le
n \epsilon_3$.
As noted in the truncation-error remark (`app/appendix4.tex:38–43`), the linear factor $n$ arises
from bounding each local score norm $\|\nabla_{\theta_i} \log \pi_{\theta_i}^i\|_2 \le M_\pi$
individually rather than assuming a constant bound on the global score norm. -/
theorem estimator_exact_setting_error
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar qErr : ℝ}
    (hμBar : 0 ≤ μBar) (hqErr : 0 ≤ qErr)
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet)
    (μ : EuclideanSpace ℝ (Fin n)) (hμ : μ ∈ dualBox n μBar)
    (hq_f : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.f j) qErr)
    (hq_g : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.g j) qErr) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦
        (1 / (n : ℝ)) * prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)) -
      gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ‖ ^ 2 = 0 ∧
    ‖WithLp.toLp 2 (fun i : Fin n ↦
        truncatedPolicyGrad mdp prob π κ θ μ.ofLp sBar aBar i) -
      gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ.ofLp) θ‖ ^ 2 ≤
      (n : ℝ) * ((1 + μBar) * M_π * qErr / (1 - mdp.discount)) ^ 2 ∧
    ‖WithLp.toLp 2 (fun i : Fin n ↦
        truncatedPolicyGrad mdp prob π κ θ μ.ofLp sBar aBar i) -
      gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ.ofLp) θ‖ ^ 2 ≤
      (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr := by
  have hdual : ‖WithLp.toLp 2 (fun i : Fin n ↦
        (1 / (n : ℝ)) * prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)) -
      gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ‖ ^ 2 = 0 := by
    rw [(hasGradientAt_lagrangianParam_dual mdp prob π θ μ).gradient]
    have heq : (WithLp.toLp 2 fun i : Fin n ↦
        (1 / (n : ℝ)) * prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)) =
        WithLp.toLp 2 fun i : Fin n ↦
          (1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i := by
      ext i
      change (1 / (n : ℝ)) * prob.g i _ = (1 / (n : ℝ)) * prob.constraintValue mdp _ i
      rw [SafeMARLProblem.constraintValue_def]
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
  obtain ⟨_, hutil_all⟩ := (hasUtilityLipschitzGrad_iff mdp prob L_lam).mp hutil
  obtain ⟨hM_π_pos, _, hpol_at, _⟩ :=
    (hasBoundedScoreAndSmoothUtilities_iff mdp prob π ThetaSet M_π L_θ).mp hpol
  obtain ⟨hscore_all, _, _⟩ := hpol_at θ hθ
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hμ_abs : ∀ j : Fin n, |μ.ofLp j| ≤ μBar := fun j ↦ by
    have hj := mem_dualBox_iff.mp hμ j
    change |μ j| ≤ μBar; rw [abs_of_nonneg hj.1]; exact hj.2
  have htight : ‖WithLp.toLp 2 (fun i : Fin n ↦
        truncatedPolicyGrad mdp prob π κ θ μ.ofLp sBar aBar i) -
      gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ.ofLp) θ‖ ^ 2 ≤
      (n : ℝ) * ((1 + μBar) * M_π * qErr / (1 - mdp.discount)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    change ‖truncatedPolicyGrad mdp prob π κ θ μ.ofLp sBar aBar i -
      gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ.ofLp) θ i‖ ^ 2 ≤ _
    have hnorm := norm_truncatedPolicyGrad_sub_le_of_decay mdp prob π κ θ μ.ofLp sBar aBar i
      hμBar hqErr (fun j s aj ↦ (hscore_all j s aj).1) (fun j s aj ↦ (hscore_all j s aj).2.1)
      (fun j ↦ ((hutil_all j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).1)
      (fun j ↦ ((hutil_all j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).2)
      (fun s ai ↦ (hscore_all i s ai).2.2) hμ_abs hq_f hq_g
    exact sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (norm_nonneg _)) hnorm
  have hloose : (n : ℝ) * ((1 + μBar) * M_π * qErr / (1 - mdp.discount)) ^ 2 ≤
      (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr := by
    rw [estimatorEps3_def]
    nlinarith [Nat.cast_nonneg (α := ℝ) n,
      sq_nonneg ((1 + μBar) * M_π * qErr / (1 - mdp.discount))]
  exact ⟨hdual, htight, htight.trans hloose⟩

end ExactSettingRemarks

attribute [nolint defsWithUnderscore] empiricalDualGrad empiricalLocalOccupancy
  empiricalPolicyGrad empiricalShadowReward estimatorEps1 estimatorEps2 estimatorEps3
  estimatorEpsMu estimatorEpsTheta trajLocalOccupancy trajPolicyGradTerm

end Papers.arxiv_2305_17568
