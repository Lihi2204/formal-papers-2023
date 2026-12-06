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

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PolicyGradientExt
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2305_17568.MDPFormulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linter.Style
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Parameterized Factorized Policies, Shadow Q-Functions, and Policy Gradients

Formalization of the parameterized factorized policy setup, shadow rewards and shadow Q-functions
(`Definition 3.1`), the policy gradient theorem under general
parameterization (`Lemma D.1`), and the primal and dual
Lagrangian gradient identities of Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad
Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General Utilities*
(`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.GlobalParam`, `Papers.arxiv_2305_17568.paramSingle`,
  `Papers.arxiv_2305_17568.paramUpdate`, `Papers.arxiv_2305_17568.ParamFactorizedPolicy`,
  `Papers.arxiv_2305_17568.evalParamPolicy`: Hilbert product parameter spaces `PiLp 2 Θ`,
  coordinate injections/updates, and parameterized factorized policies.
* `Papers.arxiv_2305_17568.localScore`, `Papers.arxiv_2305_17568.globalScore`,
  `Papers.arxiv_2305_17568.sum_toReal_smul_localScore_eq_zero`,
  `Papers.arxiv_2305_17568.globalScore_eq_toLp_localScore`: local and global score functions,
  centered expectation property, and factorized decomposition
  $\nabla_{\theta_i} \log \pi_\theta(a \mid s) =
  \nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s)$.
* `Papers.arxiv_2305_17568.eucGrad`, `Papers.arxiv_2305_17568.shadowReward`,
  `Papers.arxiv_2305_17568.liftLocalReward`, `Papers.arxiv_2305_17568.localRewardQValue`,
  `Papers.arxiv_2305_17568.shadowQValue`: Euclidean gradients on finite occupancy spaces, shadow
  rewards $r_{f_i}^\pi, r_{g_i}^\pi$, and shadow Q-functions $Q_{f_i}^\pi, Q_{g_i}^\pi$.
* `Papers.arxiv_2305_17568.hasGradientAt_policyValue`,
  `Papers.arxiv_2305_17568.gradient_policyValue_eq_sum_euc`,
  `Papers.arxiv_2305_17568.gradient_policyValue_eq_discountedExpectation`,
  `Papers.arxiv_2305_17568.hasSum_policyGradient_trajectoryQ`,
  `Papers.arxiv_2305_17568.hasSum_policyGradient_reinforce`: Lemma D.1 establishing the value
  gradient, occupancy-flow chain formula, $d^\pi$-expectation form, and infinite discounted
  trajectory series representations on arbitrary complete Hilbert parameter spaces.
* `Papers.arxiv_2305_17568.hasGradientAt_localUtilityParam`,
  `Papers.arxiv_2305_17568.hasGradientAt_globalObjectiveParam`,
  `Papers.arxiv_2305_17568.hasGradientAt_lagrangianParam`,
  `Papers.arxiv_2305_17568.gradient_lagrangianParam_apply`,
  `Papers.arxiv_2305_17568.hasGradientAt_lagrangianParam_dual`: chain rule via shadow rewards
  and primal/dual gradients of the decentralized Lagrangian.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`:
- Section 2 & Section 3: `GlobalParam`,
  `ParamFactorizedPolicy`, `localScore`, `globalScore`, `shadowReward`, `shadowQValue`,
  `hasGradientAt_localUtilityParam`, `hasGradientAt_lagrangianParam`,
  `gradient_lagrangianParam_apply`.
- Appendix D.2 (`Lemma D.1`):
  `hasGradientAt_policyValue`, `gradient_policyValue_eq_sum_euc`,
  `gradient_policyValue_eq_discountedExpectation`, `hasSum_policyGradient_trajectoryQ`,
  `hasSum_policyGradient_reinforce`.
- Section 3.3 & Appendix F.2: `hasGradientAt_lagrangianParam_dual`.

## Formalization Notes

None in the declarations of this module.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section ParameterSpaces

variable {n : ℕ}

/-- Global concatenated parameter space
$\Theta = \Theta_1 \times \Theta_2 \times \dots \times \Theta_n$ equipped with the $\ell_2$
Hilbert inner product structure `PiLp 2 Θ`. -/
abbrev GlobalParam (Θ : Fin n → Type*) : Type _ := PiLp 2 Θ

/-- Inject a local vector $v \in \Theta_i$ into the $i$-th coordinate of `GlobalParam Θ`. -/
def paramSingle {Θ : Fin n → Type*} [∀ i, Zero (Θ i)] (i : Fin n) (v : Θ i) :
    GlobalParam Θ :=
  WithLp.toLp 2 (Pi.single i v)

/-- Definitional unfolding of `paramSingle`. -/
theorem paramSingle_def {Θ : Fin n → Type*} [∀ i, Zero (Θ i)] (i : Fin n) (v : Θ i) :
    paramSingle i v = WithLp.toLp 2 (Pi.single i v) := (rfl)

/-- Evaluation of `paramSingle` at coordinate `i`. -/
@[simp]
theorem paramSingle_self {Θ : Fin n → Type*} [∀ i, Zero (Θ i)] (i : Fin n) (v : Θ i) :
    paramSingle i v i = v := by
  change (Pi.single i v : ∀ k, Θ k) i = v
  rw [Pi.single_eq_same]

/-- Evaluation of `paramSingle` at a distinct coordinate `j ≠ i`. -/
@[simp]
theorem paramSingle_of_ne {Θ : Fin n → Type*} [∀ i, Zero (Θ i)] {i j : Fin n} (hji : j ≠ i)
    (v : Θ i) :
    paramSingle i v j = 0 := by
  change (Pi.single i v : ∀ k, Θ k) j = 0
  exact Pi.single_eq_of_ne hji v

/-- Replace the $i$-th coordinate of $\theta \in \mathrm{GlobalParam}\,\Theta$ by $\theta_i$. -/
def paramUpdate {Θ : Fin n → Type*} (θ : GlobalParam Θ) (i : Fin n) (θi : Θ i) :
    GlobalParam Θ :=
  WithLp.toLp 2 (Function.update θ.ofLp i θi)

/-- Definitional unfolding of `paramUpdate`. -/
theorem paramUpdate_def {Θ : Fin n → Type*} (θ : GlobalParam Θ) (i : Fin n) (θi : Θ i) :
    paramUpdate θ i θi = WithLp.toLp 2 (Function.update θ.ofLp i θi) := (rfl)

/-- Evaluation of `paramUpdate` at the updated coordinate `i`. -/
@[simp]
theorem paramUpdate_self {Θ : Fin n → Type*} (θ : GlobalParam Θ) (i : Fin n) (θi : Θ i) :
    paramUpdate θ i θi i = θi := by
  change Function.update θ.ofLp i θi i = θi
  exact Function.update_self i θi θ.ofLp

/-- Evaluation of `paramUpdate` at an unchanged coordinate `j ≠ i`. -/
@[simp]
theorem paramUpdate_of_ne {Θ : Fin n → Type*} (θ : GlobalParam Θ) {i j : Fin n} (hji : j ≠ i)
    (θi : Θ i) :
    paramUpdate θ i θi j = θ j := by
  change Function.update θ.ofLp i θi j = θ.ofLp j
  exact Function.update_of_ne hji θi θ.ofLp

/-- Updating coordinate `i` with its existing value recovers `θ`. -/
@[simp]
theorem paramUpdate_self_apply {Θ : Fin n → Type*} (θ : GlobalParam Θ) (i : Fin n) :
    paramUpdate θ i (θ i) = θ := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem inner_paramSingle_left {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    (i : Fin n) (u : Θ i) (v : GlobalParam Θ) :
    ⟪paramSingle i u, v⟫_ℝ = ⟪u, v i⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · rw [show (paramSingle i u).ofLp j = paramSingle i u j from rfl, paramSingle_of_ne hj,
      inner_zero_left]
  · rw [show (paramSingle i u).ofLp i = paramSingle i u i from rfl, paramSingle_self]

private theorem sum_paramSingle_eq {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] (g : ∀ i : Fin n, Θ i) :
    (∑ i : Fin n, paramSingle i (g i)) = WithLp.toLp 2 g := by
  ext j
  change (∑ i : Fin n, paramSingle i (g i)).ofLp j = g j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single j (fun i _ hij ↦ paramSingle_of_ne hij.symm (g i))
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
  exact paramSingle_self j (g j)

private def paramProjCLM (Θ : Fin n → Type*) [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, NormedSpace ℝ (Θ i)] (i : Fin n) : GlobalParam Θ →L[ℝ] Θ i :=
  LinearMap.mkContinuous
    { toFun := fun θ ↦ θ i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun θ ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le θ i)

private def paramSingleCLM (Θ : Fin n → Type*) [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, NormedSpace ℝ (Θ i)] (i : Fin n) : Θ i →L[ℝ] GlobalParam Θ :=
  LinearMap.mkContinuous
    { toFun := paramSingle i
      map_add' := fun u v ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      map_smul' := fun c u ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
    1
    (fun v ↦ by
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg v), PiLp.norm_eq_of_L2]
      refine le_of_eq (congr_arg Real.sqrt ?_)
      rw [Finset.sum_eq_single i]
      · change ‖paramSingle i v i‖ ^ 2 = ‖v‖ ^ 2
        rw [paramSingle_self]
      · intro j _ hj
        change ‖paramSingle i v j‖ ^ 2 = 0
        rw [paramSingle_of_ne hj, norm_zero]
        norm_num
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi)

private theorem hasGradientAt_comp_paramProj {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] {i : Fin n} {φ : Θ i → ℝ} {g : Θ i} {θ : GlobalParam Θ}
    (hφ : HasGradientAt φ g (θ i)) :
    HasGradientAt (fun θ' : GlobalParam Θ ↦ φ (θ' i)) (paramSingle i g) θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hφ ⊢
  have hcomp : HasFDerivAt (fun θ' : GlobalParam Θ ↦ φ (θ' i))
      ((InnerProductSpace.toDual ℝ (Θ i) g).comp (paramProjCLM Θ i)) θ :=
    hφ.comp θ (paramProjCLM Θ i).hasFDerivAt
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  change ⟪paramSingle i g, v⟫_ℝ = ⟪g, v i⟫_ℝ
  exact inner_paramSingle_left i g v

private theorem hasGradientAt_comp_paramUpdate {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] {φ : GlobalParam Θ → ℝ} {g : GlobalParam Θ}
    {θ : GlobalParam Θ} (i : Fin n) (hφ : HasGradientAt φ g θ) :
    HasGradientAt (fun θi' : Θ i ↦ φ (paramUpdate θ i θi')) (g i) (θ i) := by
  rw [hasGradientAt_iff_hasFDerivAt] at hφ ⊢
  have hupd : HasFDerivAt (fun θi' : Θ i ↦ paramUpdate θ i θi') (paramSingleCLM Θ i) (θ i) := by
    have heq : (fun θi' : Θ i ↦ paramUpdate θ i θi') =
        fun θi' ↦ (θ - paramSingle i (θ i)) + paramSingleCLM Θ i θi' := by
      ext θi' j
      change paramUpdate θ i θi' j = (θ - paramSingle i (θ i) + paramSingle i θi') j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [heq]
    exact (paramSingleCLM Θ i).hasFDerivAt.const_add _
  rw [← paramUpdate_self_apply θ i] at hφ
  have hcomp : HasFDerivAt (fun θi' : Θ i ↦ φ (paramUpdate θ i θi'))
      ((InnerProductSpace.toDual ℝ (GlobalParam Θ) g).comp (paramSingleCLM Θ i)) (θ i) :=
    hφ.comp (θ i) hupd
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, paramSingleCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change ⟪g i, v⟫_ℝ = ⟪g, paramSingle i v⟫_ℝ
  calc
    ⟪g i, v⟫_ℝ = ⟪v, g i⟫_ℝ := real_inner_comm _ _
    _ = ⟪paramSingle i v, g⟫_ℝ := (inner_paramSingle_left i v g).symm
    _ = ⟪g, paramSingle i v⟫_ℝ := real_inner_comm _ _

/-- A parameterized factorized multi-agent policy assigns to each agent `i : Fin n` and local
parameter $\theta_i \in \Theta_i$ a local stochastic policy $\pi_{\theta_i}^i : \mathcal{S} \to
\Delta(\mathcal{A}_i)$. -/
abbrev ParamFactorizedPolicy (Θ : Fin n → Type*) (S A : Fin n → Type*) : Type _ :=
  ∀ i : Fin n, Θ i → LocalPolicy S A i

/-- Evaluate a parameterized factorized policy at a global parameter vector $\theta \in \Theta$
to obtain a `FactorizedPolicy S A`. -/
def evalParamPolicy {Θ S A : Fin n → Type*} (π : ParamFactorizedPolicy Θ S A)
    (θ : GlobalParam Θ) : FactorizedPolicy S A :=
  fun i ↦ π i (θ i)

/-- Definitional unfolding of `evalParamPolicy`. -/
theorem evalParamPolicy_def {Θ S A : Fin n → Type*} (π : ParamFactorizedPolicy Θ S A)
    (θ : GlobalParam Θ) :
    evalParamPolicy π θ = fun i ↦ π i (θ i) := (rfl)

/-- Coordinate evaluation of `evalParamPolicy`. -/
@[simp]
theorem evalParamPolicy_apply {Θ S A : Fin n → Type*} (π : ParamFactorizedPolicy Θ S A)
    (θ : GlobalParam Θ) (i : Fin n) :
    evalParamPolicy π θ i = π i (θ i) := (rfl)

end ParameterSpaces

section ScoreFunctions

variable {n : ℕ} {Θ S A : Fin n → Type*}

/-- Local score vector $\nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s) \in \Theta_i$. -/
def localScore [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] (π : ParamFactorizedPolicy Θ S A) (i : Fin n) (θi : Θ i)
    (s : GlobalState S) (ai : A i) : Θ i :=
  gradient (fun θi' ↦ Real.log (π i θi' s ai).toReal) θi

/-- Definitional unfolding of `localScore`. -/
theorem localScore_def [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] (π : ParamFactorizedPolicy Θ S A) (i : Fin n) (θi : Θ i)
    (s : GlobalState S) (ai : A i) :
    localScore π i θi s ai =
      gradient (fun θi' ↦ Real.log (π i θi' s ai).toReal) θi := (rfl)

/-- Global score vector $\nabla_\theta \log \pi_\theta(a \mid s) \in \mathrm{GlobalParam}\,\Theta$
for a parameterized factorized policy. -/
def globalScore [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (s : GlobalState S)
    (a : GlobalAction A) : GlobalParam Θ :=
  gradient (fun θ' ↦ Real.log (globalPolicy (evalParamPolicy π θ') s a).toReal) θ

/-- Definitional unfolding of `globalScore`. -/
theorem globalScore_def [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (s : GlobalState S)
    (a : GlobalAction A) :
    globalScore π θ s a =
      gradient (fun θ' ↦ Real.log (globalPolicy (evalParamPolicy π θ') s a).toReal) θ := (rfl)

/-- Log-derivative chain rule for a general positive differentiable action probability
$\theta' \mapsto (\pi_{\theta'}(a \mid s)).\mathrm{toReal}$ on an arbitrary complete Hilbert space
`E`. -/
theorem hasGradientAt_toReal_eq_smul_log {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (p : E → ℝ) {θ : E} (hp_pos : 0 < p θ)
    (hp_diff : DifferentiableAt ℝ p θ) :
    HasGradientAt p (p θ • gradient (fun θ' ↦ Real.log (p θ')) θ) θ := by
  have hlog : HasGradientAt (fun θ' ↦ Real.log (p θ'))
      ((p θ)⁻¹ • gradient p θ) θ :=
    HasDerivAt.comp_hasGradientAt (Real.hasDerivAt_log hp_pos.ne') hp_diff.hasGradientAt
  have hgrad_log : gradient (fun θ' ↦ Real.log (p θ')) θ = (p θ)⁻¹ • gradient p θ :=
    hlog.gradient
  rw [hgrad_log, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
  exact hp_diff.hasGradientAt

/-- Centered score identity on an arbitrary complete Hilbert space `E`: for any differentiable
positive policy $\pi_\theta(\cdot \mid s) \in \Delta(\mathcal{A})$,
$\sum_{a \in \mathcal{A}} \pi_\theta(a \mid s) \cdot \nabla_\theta \log \pi_\theta(a \mid s) = 0$.
-/
theorem sum_toReal_smul_gradient_log_eq_zero {E A₀ : Type*} [Fintype A₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (π : E → PMF A₀) (θ : E)
    (hpos : ∀ a, 0 < (π θ a).toReal)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ' ↦ (π θ' a).toReal) θ) :
    ∑ a : A₀, (π θ a).toReal • gradient (fun θ' ↦ Real.log (π θ' a).toReal) θ = 0 := by
  have hsum : HasGradientAt (fun θ' ↦ ∑ a : A₀, (π θ' a).toReal)
      (∑ a : A₀, (π θ a).toReal • gradient (fun θ' ↦ Real.log (π θ' a).toReal) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsumf := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      (hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_toReal_eq_smul_log (fun θ' ↦ (π θ' a).toReal) (hpos a) (hdiff a)))
    convert hsumf using 1
    simp only [map_sum]
  have hconst : (fun θ' : E ↦ ∑ a : A₀, (π θ' a).toReal) = fun _ ↦ (1 : ℝ) := by
    ext θ'; exact PMF.sum_toReal_eq_one (π θ')
  rw [hconst] at hsum
  exact hsum.unique (hasGradientAt_const (x := θ) (c := (1 : ℝ)))

/-- Local log-derivative identity
$\nabla_{\theta_i} \pi_{\theta_i}^i(a_i \mid s) =
\pi_{\theta_i}^i(a_i \mid s)\,\nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s)$. -/
theorem hasGradientAt_localPolicy_toReal [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (i : Fin n) (θi : Θ i) (s : GlobalState S) (ai : A i)
    (hpos : 0 < (π i θi s ai).toReal)
    (hdiff : DifferentiableAt ℝ (fun θi' ↦ (π i θi' s ai).toReal) θi) :
    HasGradientAt (fun θi' ↦ (π i θi' s ai).toReal)
      ((π i θi s ai).toReal • localScore π i θi s ai) θi := by
  rw [localScore_def]
  exact hasGradientAt_toReal_eq_smul_log (fun θi' ↦ (π i θi' s ai).toReal) hpos hdiff

/-- Zero expected local score:
$\sum_{a_i \in \mathcal{A}_i} \pi_{\theta_i}^i(a_i \mid s)\,
\nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s) = 0$. -/
theorem sum_toReal_smul_localScore_eq_zero [∀ i, Fintype (A i)]
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (i : Fin n) (θi : Θ i) (s : GlobalState S)
    (hpos : ∀ ai, 0 < (π i θi s ai).toReal)
    (hdiff : ∀ ai, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s ai).toReal) θi) :
    ∑ ai : A i, (π i θi s ai).toReal • localScore π i θi s ai = 0 := by
  simp_rw [localScore_def]
  exact sum_toReal_smul_gradient_log_eq_zero (fun θi' ↦ π i θi' s) θi hpos hdiff

/-- Factorized policy derivative: under positivity and local differentiability,
$\nabla_\theta \log \pi_\theta(a \mid s)$ is the concatenation of the local score vectors
$\{\nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s)\}_{i \in \mathcal{N}}$. -/
theorem hasGradientAt_log_globalPolicy [∀ i, Fintype (A i)]
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (s : GlobalState S)
    (a : GlobalAction A) (hpos : ∀ i, 0 < (π i (θ i) s (a i)).toReal)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s (a i)).toReal) (θ i)) :
    HasGradientAt
      (fun θ' ↦ Real.log (globalPolicy (evalParamPolicy π θ') s a).toReal)
      (WithLp.toLp 2 (fun i ↦ localScore π i (θ i) s (a i))) θ := by
  have hnhds : ∀ i : Fin n, ∀ᶠ θ' in 𝓝 θ, 0 < (π i (θ' i) s (a i)).toReal := fun i ↦ by
    have hcont : ContinuousAt (fun θ' : GlobalParam Θ ↦ (π i (θ' i) s (a i)).toReal) θ :=
      ContinuousAt.comp (f := paramProjCLM Θ i) (g := fun θi' ↦ (π i θi' s (a i)).toReal)
        (hdiff i).continuousAt (paramProjCLM Θ i).continuous.continuousAt
    exact hcont.eventually (isOpen_Ioi.mem_nhds (hpos i))
  have hall : ∀ᶠ θ' in 𝓝 θ, ∀ i : Fin n, 0 < (π i (θ' i) s (a i)).toReal :=
    Filter.eventually_all.mpr hnhds
  have hev : (fun θ' : GlobalParam Θ ↦
        Real.log (globalPolicy (evalParamPolicy π θ') s a).toReal) =ᶠ[𝓝 θ]
      fun θ' : GlobalParam Θ ↦ ∑ i : Fin n, Real.log (π i (θ' i) s (a i)).toReal := by
    filter_upwards [hall] with θ' hθ'
    have hprod : (globalPolicy (evalParamPolicy π θ') s a).toReal =
        ∏ i : Fin n, (π i (θ' i) s (a i)).toReal := by
      rw [globalPolicy_apply, ENNReal.toReal_prod]
      rfl
    rw [hprod, Real.log_prod fun i _ ↦ (hθ' i).ne']
  have hsum : HasGradientAt
      (fun θ' : GlobalParam Θ ↦ ∑ i : Fin n, Real.log (π i (θ' i) s (a i)).toReal)
      (WithLp.toLp 2 (fun i ↦ localScore π i (θ i) s (a i))) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ i : Fin n, HasFDerivAt
        (fun θ' : GlobalParam Θ ↦ Real.log (π i (θ' i) s (a i)).toReal)
        (InnerProductSpace.toDual ℝ (GlobalParam Θ)
          (paramSingle i (localScore π i (θ i) s (a i)))) θ := fun i ↦ by
      have hloc : HasGradientAt (fun θi' ↦ Real.log (π i θi' s (a i)).toReal)
          (localScore π i (θ i) s (a i)) (θ i) := by
        have hcomp : HasGradientAt (fun θi' ↦ Real.log (π i θi' s (a i)).toReal)
            (((π i (θ i) s (a i)).toReal)⁻¹ •
              gradient (fun θi' ↦ (π i θi' s (a i)).toReal) (θ i)) (θ i) :=
          HasDerivAt.comp_hasGradientAt (g := fun θi' ↦ (π i θi' s (a i)).toReal)
            (Real.hasDerivAt_log (hpos i).ne') (hdiff i).hasGradientAt
        rw [localScore_def, hcomp.gradient]
        exact hcomp
      exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_comp_paramProj hloc)
    have hsumf := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
    convert hsumf using 1
    rw [← sum_paramSingle_eq (fun i ↦ localScore π i (θ i) s (a i)), map_sum]
  exact hsum.congr_of_eventuallyEq hev

/-- Decomposition of the global score vector into local score vectors:
`globalScore π θ s a = WithLp.toLp 2 (fun i ↦ localScore π i (θ i) s (a i))`. -/
theorem globalScore_eq_toLp_localScore [∀ i, Fintype (A i)]
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (s : GlobalState S)
    (a : GlobalAction A) (hpos : ∀ i, 0 < (π i (θ i) s (a i)).toReal)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s (a i)).toReal) (θ i)) :
    globalScore π θ s a = WithLp.toLp 2 (fun i ↦ localScore π i (θ i) s (a i)) := by
  rw [globalScore_def]
  exact (hasGradientAt_log_globalPolicy π θ s a hpos hdiff).gradient

/-- Coordinate identity (supporting Eq. (10)):
$(\nabla_\theta \log \pi_\theta(a \mid s))_i = \nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s)$.
-/
theorem globalScore_apply [∀ i, Fintype (A i)]
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (s : GlobalState S)
    (a : GlobalAction A) (hpos : ∀ i, 0 < (π i (θ i) s (a i)).toReal)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s (a i)).toReal) (θ i)) (i : Fin n) :
    globalScore π θ s a i = localScore π i (θ i) s (a i) := by
  rw [globalScore_eq_toLp_localScore π θ s a hpos hdiff]

/-- Squared $\ell_2$-norm splitting for the global score vector
$\|\nabla_\theta \log \pi_\theta(a \mid s)\|_2^2 =
\sum_{i \in \mathcal{N}} \|\nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s)\|_2^2$. -/
theorem norm_sq_globalScore_eq_sum [∀ i, Fintype (A i)]
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (s : GlobalState S)
    (a : GlobalAction A) (hpos : ∀ i, 0 < (π i (θ i) s (a i)).toReal)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s (a i)).toReal) (θ i)) :
    ‖globalScore π θ s a‖ ^ 2 = ∑ i : Fin n, ‖localScore π i (θ i) s (a i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (globalScore π θ s a).ofLp i = globalScore π θ s a i from rfl,
      globalScore_apply π θ s a hpos hdiff i]

/-- Differentiability of `globalPolicy` from local differentiability. -/
theorem differentiableAt_globalPolicy_toReal [∀ i, Fintype (A i)]
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, NormedSpace ℝ (Θ i)]
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (s : GlobalState S)
    (a : GlobalAction A)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s (a i)).toReal) (θ i)) :
    DifferentiableAt ℝ (fun θ' ↦ (globalPolicy (evalParamPolicy π θ') s a).toReal) θ := by
  have heq : (fun θ' : GlobalParam Θ ↦ (globalPolicy (evalParamPolicy π θ') s a).toReal) =
      fun θ' : GlobalParam Θ ↦ ∏ i : Fin n, (π i (θ' i) s (a i)).toReal := by
    ext θ'; rw [globalPolicy_apply, ENNReal.toReal_prod]; rfl
  rw [heq]
  have hterm : ∀ i : Fin n,
      DifferentiableAt ℝ (fun θ' : GlobalParam Θ ↦ (π i (θ' i) s (a i)).toReal) θ := by
    intro i
    change DifferentiableAt ℝ ((fun θi' : Θ i ↦ (π i θi' s (a i)).toReal) ∘ paramProjCLM Θ i) θ
    exact (hdiff i).comp θ (paramProjCLM Θ i).differentiableAt
  have hprod : ∀ s' : Finset (Fin n),
      DifferentiableAt ℝ
        (fun θ' : GlobalParam Θ ↦ ∏ i ∈ s', (π i (θ' i) s (a i)).toReal) θ := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp [differentiableAt_const]
    | @insert i s' hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hterm i).mul ih
  exact hprod Finset.univ

/-- Strict positivity of `globalPolicy` from local positivity. -/
theorem globalPolicy_toReal_pos [∀ i, Fintype (A i)] (π : FactorizedPolicy S A)
    (s : GlobalState S) (a : GlobalAction A) (hpos : ∀ i, 0 < (π i s (a i)).toReal) :
    0 < (globalPolicy π s a).toReal := by
  rw [globalPolicy_apply, ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ ↦ hpos i

end ScoreFunctions

section EuclideanGradientAndShadow

variable {n : ℕ}

/-- Coordinatewise Euclidean gradient $\nabla_\lambda u(\lambda) \in \mathbb{R}^\iota$ of a
functional $u : (\iota \to \mathbb{R}) \to \mathbb{R}$, given by directional Fr\'echet derivatives
along standard basis vectors. -/
def eucGrad {ι : Type*} (u : (ι → ℝ) → ℝ) (lam : ι → ℝ) : ι → ℝ :=
  fun p ↦ fderiv ℝ u lam
    (@Pi.single ι (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (Classical.decEq _) p 1)

/-- Definitional unfolding of `eucGrad`. -/
theorem eucGrad_def {ι : Type*} (u : (ι → ℝ) → ℝ) (lam : ι → ℝ) :
    eucGrad u lam = fun p ↦ fderiv ℝ u lam
      (@Pi.single ι (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (Classical.decEq _) p 1) := (rfl)

/-- Evaluation formula for `eucGrad` under `DecidableEq`. -/
theorem eucGrad_apply {ι : Type*} [DecidableEq ι] (u : (ι → ℝ) → ℝ) (lam : ι → ℝ) (p : ι) :
    eucGrad u lam p = fderiv ℝ u lam (Pi.single p 1) := by
  rw [eucGrad_def]
  change fderiv ℝ u lam (@Pi.single ι (fun _ ↦ ℝ) _ (Classical.decEq _) p 1) =
    fderiv ℝ u lam (@Pi.single ι (fun _ ↦ ℝ) _ inferInstance p 1)
  rw [Subsingleton.elim (Classical.decEq ι) inferInstance]

/-- Fr\'echet derivative pairing formula on a finite coordinate space:
`fderiv ℝ u lam v = ∑ p, eucGrad u lam p * v p`. -/
theorem fderiv_eq_sum_eucGrad_mul {ι : Type*} [Fintype ι] (u : (ι → ℝ) → ℝ) (lam v : ι → ℝ) :
    fderiv ℝ u lam v = ∑ p : ι, eucGrad u lam p * v p := by
  classical
  have hv : v = ∑ p : ι, v p • Pi.single p 1 := by
    ext q
    rw [Finset.sum_apply, Finset.sum_eq_single q
      (fun p _ hpq ↦ by simp [Pi.single_eq_of_ne hpq.symm]) (by simp)]
    simp
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, eucGrad_apply]

/-- Differentiability of `linearUtility r` everywhere. -/
theorem differentiable_linearUtility {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (r : Si × Ai → ℝ) :
    Differentiable ℝ (linearUtility r) := by
  intro lam
  have heq : linearUtility r = fun x : Si × Ai → ℝ ↦ ∑ p : Si × Ai, r p * x p := by
    ext x; exact linearUtility_apply r x
  rw [heq]
  exact DifferentiableAt.fun_sum fun p _ ↦
    (differentiableAt_const (r p)).mul (differentiableAt_apply p lam)

/-- Exact Euclidean gradient of `linearUtility r`: `eucGrad (linearUtility r) lam = r`. -/
@[simp]
theorem eucGrad_linearUtility {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (r : Si × Ai → ℝ) (lam : Si × Ai → ℝ) :
    eucGrad (linearUtility r) lam = r := by
  classical
  ext p
  let L : (Si × Ai → ℝ) →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := linearUtility r
          map_add' := fun x y ↦ by
            simp only [linearUtility_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            simp only [linearUtility_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      cont := by
        have heq : linearUtility r = fun x : Si × Ai → ℝ ↦ ∑ q : Si × Ai, r q * x q := by
          ext x; exact linearUtility_apply r x
        rw [heq]
        fun_prop }
  have hf : fderiv ℝ (linearUtility r) lam = L := L.hasFDerivAt.fderiv
  rw [eucGrad_apply, hf]
  change linearUtility r (Pi.single p (1 : ℝ)) = r p
  rw [linearUtility_apply]
  refine (Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (by simp)).trans ?_
  · rw [Pi.single_eq_of_ne hqp, mul_zero]
  · rw [Pi.single_eq_same, mul_one]

/-- Hilbert-space chain rule for composing $u : (\iota \to \mathbb{R}) \to \mathbb{R}$ with a
coordinatewise differentiable vector-valued map $\lambda : E \to (\iota \to \mathbb{R})$:
$\nabla_\theta u(\lambda(\theta)) = \sum_{p \in \iota} (\nabla_\lambda u(\lambda(\theta)))_p
\cdot \nabla_\theta \lambda(\theta)_p$. -/
theorem hasGradientAt_comp_eucGrad {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : (ι → ℝ) → ℝ} {lam : E → ι → ℝ} {g : ι → E} {θ : E}
    (hu : DifferentiableAt ℝ u (lam θ))
    (hlam : ∀ p : ι, HasGradientAt (fun θ' ↦ lam θ' p) (g p) θ) :
    HasGradientAt (fun θ' ↦ u (lam θ')) (∑ p : ι, eucGrad u (lam θ) p • g p) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlam_f : HasFDerivAt lam
      (ContinuousLinearMap.pi fun p ↦ InnerProductSpace.toDual ℝ E (g p)) θ :=
    hasFDerivAt_pi'.mpr fun p ↦ (hasGradientAt_iff_hasFDerivAt.mp (hlam p))
  have hcomp : HasFDerivAt (fun θ' : E ↦ u (lam θ'))
      ((fderiv ℝ u (lam θ)).comp
        (ContinuousLinearMap.pi fun p ↦ InnerProductSpace.toDual ℝ E (g p))) θ :=
    hu.hasFDerivAt.comp θ hlam_f
  convert hcomp using 1
  ext v
  change ⟪∑ p : ι, eucGrad u (lam θ) p • g p, v⟫_ℝ =
    fderiv ℝ u (lam θ) (fun p ↦ ⟪g p, v⟫_ℝ)
  rw [sum_inner]
  simp_rw [real_inner_smul_left]
  exact (fderiv_eq_sum_eucGrad_mul u (lam θ) fun p ↦ ⟪g p, v⟫_ℝ).symm

section LiftLocalReward

variable {S A : Fin n → Type*}

/-- Lift a local agent-$i$ reward $r_i : \mathcal{S}_i \times \mathcal{A}_i \to \mathbb{R}$
to a global state-action reward $(s, a) \mapsto r_i(s_i, a_i)$. -/
def liftLocalReward (i : Fin n) (r : S i × A i → ℝ) (s : GlobalState S)
    (a : GlobalAction A) : ℝ :=
  r (s i, a i)

/-- Definitional unfolding of `liftLocalReward`. -/
theorem liftLocalReward_def (i : Fin n) (r : S i × A i → ℝ) :
    liftLocalReward i r = fun s a ↦ r (s i, a i) := (rfl)

/-- Pointwise evaluation formula for `liftLocalReward`. -/
@[simp]
theorem liftLocalReward_apply (i : Fin n) (r : S i × A i → ℝ) (s : GlobalState S)
    (a : GlobalAction A) :
    liftLocalReward i r s a = r (s i, a i) := (rfl)

/-- Additivity of `liftLocalReward` in the local reward vector. -/
theorem liftLocalReward_add (i : Fin n) (r₁ r₂ : S i × A i → ℝ) :
    liftLocalReward i (r₁ + r₂) = liftLocalReward i r₁ + liftLocalReward i r₂ := (rfl)

/-- Scalar multiplication equivariance of `liftLocalReward`. -/
theorem liftLocalReward_smul (i : Fin n) (c : ℝ) (r : S i × A i → ℝ) :
    liftLocalReward i (c • r) = c • liftLocalReward i r := (rfl)

/-- Subtraction equivariance of `liftLocalReward`. -/
theorem liftLocalReward_sub (i : Fin n) (r₁ r₂ : S i × A i → ℝ) :
    liftLocalReward i (r₁ - r₂) = liftLocalReward i r₁ - liftLocalReward i r₂ := (rfl)

end LiftLocalReward

section ShadowDefinitions

variable {S A : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Local shadow reward (`Definition 3.1`)
$r_{u_i}^\pi \coloneqq \nabla_{\lambda_i} u_i(\lambda_i^\pi) \in
\mathbb{R}^{\mathcal{S}_i \times \mathcal{A}_i}$ for a local utility $u_i$. -/
def shadowReward (i : Fin n) (u : (S i × A i → ℝ) → ℝ) (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) : S i × A i → ℝ :=
  eucGrad u (fun p ↦ localOccupancy mdp π i p.1 p.2)

/-- Definitional unfolding of `shadowReward`. -/
theorem shadowReward_def (i : Fin n) (u : (S i × A i → ℝ) → ℝ) (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) :
    shadowReward i u mdp π = eucGrad u (fun p ↦ localOccupancy mdp π i p.1 p.2) := by rfl

/-- For a linear utility `linearUtility r`, the shadow reward is identically `r`. -/
@[simp]
theorem shadowReward_linearUtility (i : Fin n) (r : S i × A i → ℝ) (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) :
    shadowReward i (linearUtility r) mdp π = r :=
  eucGrad_linearUtility r (fun p ↦ localOccupancy mdp π i p.1 p.2)

/-- Global state-action Q-function $Q^\pi(\tilde{r}_i; s, a)$ associated with a local reward
$r_i : \mathcal{S}_i \times \mathcal{A}_i \to \mathbb{R}$. -/
def localRewardQValue (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n)
    (r : S i × A i → ℝ) (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  ProbabilityTheory.randPolicyQValue mdp.globalTransition (liftLocalReward i r)
    mdp.discount_nonneg mdp.discount_lt_one (globalPolicy π) (s, a)

/-- Definitional unfolding of `localRewardQValue`. -/
theorem localRewardQValue_def (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n)
    (r : S i × A i → ℝ) :
    localRewardQValue mdp π i r = fun s a ↦
      ProbabilityTheory.randPolicyQValue mdp.globalTransition (liftLocalReward i r)
        mdp.discount_nonneg mdp.discount_lt_one (globalPolicy π) (s, a) := by rfl

/-- Uniform bound $|Q^\pi(\tilde{r}_i; s, a)| \le \|r_i\|_\infty / (1 - \gamma)$. -/
theorem abs_localRewardQValue_le (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (r : S i × A i → ℝ) {M : ℝ} (hr : ∀ p, |r p| ≤ M)
    (s : GlobalState S) (a : GlobalAction A) :
    |localRewardQValue mdp π i r s a| ≤ M / (1 - mdp.discount) :=
  ProbabilityTheory.abs_randPolicyQValue_le mdp.globalTransition (liftLocalReward i r)
    mdp.discount_nonneg mdp.discount_lt_one (globalPolicy π) (fun s' a' ↦ hr (s' i, a' i)) s a

/-- Local shadow Q-function (`Definition 3.1`)
$Q_{u_i}^\pi(s, a) \coloneqq Q^\pi(r_{u_i}^\pi; s, a)$ for a local utility $u_i$. -/
def shadowQValue (i : Fin n) (u : (S i × A i → ℝ) → ℝ) (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  localRewardQValue mdp π i (shadowReward i u mdp π) s a

/-- Definitional unfolding of `shadowQValue`. -/
theorem shadowQValue_def (i : Fin n) (u : (S i × A i → ℝ) → ℝ) (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (s : GlobalState S) (a : GlobalAction A) :
    shadowQValue i u mdp π s a =
      localRewardQValue mdp π i (shadowReward i u mdp π) s a := by rfl

/-- Additivity of `localRewardQValue` in the local reward vector. -/
theorem localRewardQValue_add (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (r₁ r₂ : S i × A i → ℝ) (s : GlobalState S) (a : GlobalAction A) :
    localRewardQValue mdp π i (r₁ + r₂) s a =
      localRewardQValue mdp π i r₁ s a + localRewardQValue mdp π i r₂ s a :=
  ProbabilityTheory.randPolicyQValue_add mdp.globalTransition (liftLocalReward i r₁)
    (liftLocalReward i r₂) mdp.discount_nonneg mdp.discount_lt_one (globalPolicy π) s a

/-- Homogeneous scaling of `localRewardQValue` in the local reward vector. -/
theorem localRewardQValue_smul (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (c : ℝ) (r : S i × A i → ℝ) (s : GlobalState S) (a : GlobalAction A) :
    localRewardQValue mdp π i (c • r) s a = c * localRewardQValue mdp π i r s a :=
  ProbabilityTheory.randPolicyQValue_smul mdp.globalTransition c (liftLocalReward i r)
    mdp.discount_nonneg mdp.discount_lt_one (globalPolicy π) s a

/-- Subtraction linearity of `localRewardQValue` in the local reward vector. -/
theorem localRewardQValue_sub (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (r₁ r₂ : S i × A i → ℝ) (s : GlobalState S) (a : GlobalAction A) :
    localRewardQValue mdp π i (r₁ - r₂) s a =
      localRewardQValue mdp π i r₁ s a - localRewardQValue mdp π i r₂ s a :=
  ProbabilityTheory.randPolicyQValue_sub mdp.globalTransition (liftLocalReward i r₁)
    (liftLocalReward i r₂) mdp.discount_nonneg mdp.discount_lt_one (globalPolicy π) s a

end ShadowDefinitions

end EuclideanGradientAndShadow

section PolicyGradientTheorem

variable {S A E : Type*} [Fintype S] [Fintype A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Standard discounted value function $V^\pi(r) = \langle r, \lambda^\pi \rangle$ for a
single-agent or global transition kernel $P$, initial distribution $\rho$, discount factor
$\gamma \in [0, 1)$, and policy $\pi$. -/
def globalPolicyValue (P : S → A → PMF S) (r : S → A → ℝ) (ρ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : ℝ :=
  ∑ sa : S × A,
    ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa * r sa.1 sa.2

/-- Definitional unfolding of `globalPolicyValue`. -/
theorem globalPolicyValue_def (P : S → A → PMF S) (r : S → A → ℝ) (ρ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    globalPolicyValue P r ρ hγ₀ hγ₁ π = ∑ sa : S × A,
      ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa *
        r sa.1 sa.2 := (rfl)

/-- Equivalence between `globalPolicyValue` and $\sum_s \rho(s) V^\pi(r; s)$. -/
theorem globalPolicyValue_eq_sum_randPolicyValue (P : S → A → PMF S) (r : S → A → ℝ) (ρ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    globalPolicyValue P r ρ hγ₀ hγ₁ π =
      ∑ s : S, (ρ s).toReal * ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π s := by
  rw [globalPolicyValue_def, Fintype.sum_prod_type]
  exact ProbabilityTheory.sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ _ π

/-- Differentiability of each coordinate $\theta' \mapsto \lambda^{\pi_{\theta'}}(s, a)$ at $\theta$
when the policy probabilities $\theta' \mapsto \pi_{\theta'}(a' \mid s')$ are differentiable. -/
theorem hasGradientAt_policyOccupancyFlow_coord (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : E → S → PMF A) (θ : E)
    (hdiff : ∀ s a, DifferentiableAt ℝ (fun θ' ↦ (π θ' s a).toReal) θ) (sa : S × A) :
    ∃ g : E, HasGradientAt
      (fun θ' ↦ ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s ↦ (ρ s).toReal) (π θ') sa)
      g θ := by
  classical
  let ind : S → A → ℝ := fun s' a' ↦ if (s', a') = sa then 1 else 0
  let dπ : S → A → E →L[ℝ] ℝ := fun s a ↦ fderiv ℝ (fun θ' ↦ (π θ' s a).toReal) θ
  have hfderiv := ProbabilityTheory.hasFDerivAt_sum_policyOccupancyFlow_mul_reward P ind hγ₀ hγ₁
    (μ := fun s ↦ (ρ s).toReal) (fun _ ↦ ENNReal.toReal_nonneg) π dπ θ
    fun s a ↦ (hdiff s a).hasFDerivAt
  have heq : (fun θ' : E ↦ ∑ sa' : S × A,
        ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ') sa' *
          ind sa'.1 sa'.2) =
      fun θ' ↦ ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s ↦ (ρ s).toReal) (π θ') sa := by
    ext θ'
    refine (Finset.sum_eq_single sa (fun sa' _ hsa ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ sa) h)).trans ?_
    · change ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ') sa' *
          (if (sa'.1, sa'.2) = sa then 1 else 0) = 0
      have hne : (sa'.1, sa'.2) ≠ sa := by
        simpa [Prod.mk.eta] using hsa
      simp [hne]
    · change ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ') sa *
          (if (sa.1, sa.2) = sa then 1 else 0) = _
      have heq_sa : (sa.1, sa.2) = sa := Prod.mk.eta
      simp [heq_sa]
  rw [heq] at hfderiv
  exact ⟨_, hasFDerivAt_iff_hasGradientAt.mp hfderiv⟩

/-- Policy gradient theorem (`Lemma D.1`):
under positivity and differentiability of $\pi_{\theta'}(\cdot \mid s)$ at $\theta \in E$,
$V^{\pi_{\theta'}}(r)$ has gradient at $\theta$ given by the $d^{\pi_\theta}$-expectation formula
$\frac{1}{1 - \gamma}\sum_{s, a} d^{\pi_\theta}(s)\,\pi_\theta(a \mid s)\,Q^{\pi_\theta}(r; s, a)
\cdot \nabla_\theta \log \pi_\theta(a \mid s)$. -/
theorem hasGradientAt_policyValue (P : S → A → PMF S) (r : S → A → ℝ) (ρ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : E → S → PMF A) (θ : E)
    (hpos : ∀ s a, 0 < (π θ s a).toReal)
    (hdiff : ∀ s a, DifferentiableAt ℝ (fun θ' ↦ (π θ' s a).toReal) θ) :
    HasGradientAt (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π)
      ((1 - γ)⁻¹ • ∑ s : S,
        ((1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal)
          (π θ) s) •
          ∑ a : A, (π θ s a).toReal •
            (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) (s, a) •
              gradient (fun θ' ↦ Real.log (π θ' s a).toReal) θ)) θ := by
  let score : S → A → E := fun s a ↦ gradient (fun θ' ↦ Real.log (π θ' s a).toReal) θ
  let dπ : S → A → E →L[ℝ] ℝ := fun s a ↦
    InnerProductSpace.toDual ℝ E ((π θ s a).toReal • score s a)
  have hdπ : ∀ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal) (dπ s a) θ := fun s a ↦
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_toReal_eq_smul_log (fun θ' ↦ (π θ' s a).toReal) (hpos s a) (hdiff s a))
  have hfderiv := ProbabilityTheory.hasFDerivAt_sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁
    (μ := fun s ↦ (ρ s).toReal) (fun _ ↦ ENNReal.toReal_nonneg) π dπ θ hdπ
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq_f : globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π = fun θ' ↦
      ∑ sa : S × A,
        ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ') sa *
          r sa.1 sa.2 := rfl
  rw [heq_f]
  convert hfderiv using 1
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  simp only [dπ, map_smul, map_sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [h1γ]

/-- Occupancy-flow chain-rule form of Lemma D.1:
$\nabla_\theta V^{\pi_\theta}(r) = r^\top \cdot \nabla_\theta \lambda^{\pi_\theta}
= \sum_{s, a} r(s, a)\,\nabla_\theta \lambda^{\pi_\theta}(s, a)$. -/
theorem gradient_policyValue_eq_sum_euc (P : S → A → PMF S) (r : S → A → ℝ) (ρ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : E → S → PMF A) (θ : E)
    (hdiff : ∀ s a, DifferentiableAt ℝ (fun θ' ↦ (π θ' s a).toReal) θ) :
    gradient (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π) θ =
      ∑ sa : S × A, r sa.1 sa.2 • gradient
        (fun θ' ↦ ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
          (fun s ↦ (ρ s).toReal) (π θ') sa) θ := by
  have hgrad : ∀ sa : S × A, HasGradientAt
      (fun θ' ↦ ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s ↦ (ρ s).toReal) (π θ') sa)
      (gradient
        (fun θ' ↦ ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
          (fun s ↦ (ρ s).toReal) (π θ') sa) θ) θ := fun sa ↦ by
    obtain ⟨g, hg⟩ := hasGradientAt_policyOccupancyFlow_coord P ρ hγ₀ hγ₁ π θ hdiff sa
    rwa [hg.gradient]
  have hsum : HasGradientAt (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π)
      (∑ sa : S × A, r sa.1 sa.2 • gradient
        (fun θ' ↦ ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
          (fun s ↦ (ρ s).toReal) (π θ') sa) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsf := HasFDerivAt.fun_sum (u := Finset.univ) fun sa _ ↦
      ((hasGradientAt_iff_hasFDerivAt.mp (hgrad sa)).mul_const (r sa.1 sa.2))
    have heqf : globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π = fun θ' : E ↦
        ∑ sa : S × A, ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
          (fun s ↦ (ρ s).toReal) (π θ') sa * r sa.1 sa.2 := rfl
    rw [heqf]
    convert hsf using 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    ext v
    change ⟪r sa.1 sa.2 • _, v⟫_ℝ = (r sa.1 sa.2 • (InnerProductSpace.toDual ℝ E) _) v
    rw [real_inner_smul_left, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  exact hsum.gradient

/-- First equivalent form of Lemma D.1:
$\nabla_\theta V^{\pi_\theta}(r) = \frac{1}{1 - \gamma}
\mathbb{E}_{s \sim d^{\pi_\theta}} \mathbb{E}_{a \sim \pi_\theta(\cdot \mid s)}
[\nabla_\theta \log \pi_\theta(a \mid s)\cdot Q^{\pi_\theta}(r; s, a)]$. -/
theorem gradient_policyValue_eq_discountedExpectation (P : S → A → PMF S) (r : S → A → ℝ)
    (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : E → S → PMF A) (θ : E)
    (hpos : ∀ s a, 0 < (π θ s a).toReal)
    (hdiff : ∀ s a, DifferentiableAt ℝ (fun θ' ↦ (π θ' s a).toReal) θ) :
    gradient (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π) θ =
      (1 - γ)⁻¹ • ∑ s : S,
        ((1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal)
          (π θ) s) •
          ∑ a : A, (π θ s a).toReal •
            (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) (s, a) •
              gradient (fun θ' ↦ Real.log (π θ' s a).toReal) θ) :=
  (hasGradientAt_policyValue P r ρ hγ₀ hγ₁ π θ hpos hdiff).gradient

/-- Second equivalent form of Lemma D.1:
$\sum_{k=0}^\infty \gamma^k \mathbb{E}[\nabla_\theta \log \pi_\theta(a^k \mid s^k) \cdot
Q^{\pi_\theta}(r; s^k, a^k)]$ converges to $\nabla_\theta V^{\pi_\theta}(r)$. -/
theorem hasSum_policyGradient_trajectoryQ (P : S → A → PMF S) (r : S → A → ℝ) (ρ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : E → S → PMF A) (θ : E)
    (hpos : ∀ s a, 0 < (π θ s a).toReal)
    (hdiff : ∀ s a, DifferentiableAt ℝ (fun θ' ↦ (π θ' s a).toReal) θ) :
    HasSum
      (fun k : ℕ ↦ γ ^ k • ∑ sa : S × A,
        (ProbabilityTheory.stepStateActionPMF P ρ (π θ) k sa).toReal •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa •
            gradient (fun θ' ↦ Real.log (π θ' sa.1 sa.2).toReal) θ))
      (gradient (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π) θ) := by
  let score : S → A → E := fun s a ↦ gradient (fun θ' ↦ Real.log (π θ' s a).toReal) θ
  have hs : HasSum
      (fun k : ℕ ↦ ∑ sa : S × A,
        (γ ^ k * (ProbabilityTheory.stepStateActionPMF P ρ (π θ) k sa).toReal) •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa • score sa.1 sa.2))
      (∑ sa : S × A,
        ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ) sa •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa •
            score sa.1 sa.2)) :=
    hasSum_sum fun sa _ ↦
      (ProbabilityTheory.hasSum_pow_mul_stepStateActionPMF P ρ hγ₀ hγ₁ (π θ) sa).smul_const _
  have hterm : ∀ k : ℕ,
      (γ ^ k • ∑ sa : S × A,
        (ProbabilityTheory.stepStateActionPMF P ρ (π θ) k sa).toReal •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa •
            score sa.1 sa.2)) =
      ∑ sa : S × A,
        (γ ^ k * (ProbabilityTheory.stepStateActionPMF P ρ (π θ) k sa).toReal) •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa •
            score sa.1 sa.2) := fun k ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  have hlim :
      (∑ sa : S × A,
        ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ) sa •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa •
            score sa.1 sa.2)) =
      gradient (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π) θ := by
    rw [gradient_policyValue_eq_discountedExpectation P r ρ hγ₀ hγ₁ π θ hpos hdiff,
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
    rw [ProbabilityTheory.policyOccupancyFlow_apply]
    simp only [smul_smul, score]
    congr 1
    field_simp [h1γ]
  have hs' : HasSum
      (fun k : ℕ ↦ γ ^ k • ∑ sa : S × A,
        (ProbabilityTheory.stepStateActionPMF P ρ (π θ) k sa).toReal •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa •
            score sa.1 sa.2))
      (∑ sa : S × A,
        ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ) sa •
          (ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa •
            score sa.1 sa.2)) := by
    simpa only [← hterm] using hs
  exact hlim ▸ hs'

/-- Third equivalent form of Lemma D.1:
the causal REINFORCE cumulative-score trajectory series
$\sum_{k=0}^\infty \gamma^k \mathbb{E}[r(s^k, a^k) \sum_{k'=0}^k \nabla_\theta \log
\pi_\theta(a^{k'} \mid s^{k'})]$ converges to $\nabla_\theta V^{\pi_\theta}(r)$. -/
theorem hasSum_policyGradient_reinforce (P : S → A → PMF S) (r : S → A → ℝ) (ρ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : E → S → PMF A) (θ : E)
    (hpos : ∀ s a, 0 < (π θ s a).toReal)
    (hdiff : ∀ s a, DifferentiableAt ℝ (fun θ' ↦ (π θ' s a).toReal) θ) :
    HasSum
      (fun k : ℕ ↦ γ ^ k • ∑ τ : Fin (k + 1) → S × A,
        (ProbabilityTheory.trajectoryPMF P ρ (π θ) (k + 1) τ).toReal •
          (r (τ (Fin.last k)).1 (τ (Fin.last k)).2 •
            ∑ j : Fin (k + 1), gradient (fun θ' ↦ Real.log (π θ' (τ j).1 (τ j).2).toReal) θ))
      (gradient (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π) θ) := by
  let score : S → A → E := fun s a ↦ gradient (fun θ' ↦ Real.log (π θ' s a).toReal) θ
  have hs := ProbabilityTheory.hasSum_pow_smul_trajectoryPMF_reward_sum_score P r ρ hγ₀ hγ₁
    (π θ) score
  have hlim :
      (∑ sa : S × A,
        (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ) sa *
          ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ (π θ) sa) • score sa.1 sa.2) =
      gradient (globalPolicyValue P r ρ hγ₀ hγ₁ ∘ π) θ := by
    rw [gradient_policyValue_eq_discountedExpectation P r ρ hγ₀ hγ₁ π θ hpos hdiff,
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
    rw [ProbabilityTheory.policyOccupancyFlow_apply]
    simp only [smul_smul, score]
    congr 1
    field_simp [h1γ]
  rwa [hlim] at hs

end PolicyGradientTheorem

section MultiAgentLagrangianGradients

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

section PrimalGradients

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Coordinatewise differentiability of local occupancy measures $\theta' \mapsto
\lambda_i^{\pi_{\theta'}}(s_i, a_i)$ when local policy probabilities are differentiable. -/
theorem hasGradientAt_localOccupancy_coord (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (hdiff : ∀ i s ai, DifferentiableAt ℝ (fun θi' ↦ (π i θi' s ai).toReal) (θ i))
    (i : Fin n) (si : S i) (ai : A i) :
    ∃ g : GlobalParam Θ, HasGradientAt
      (fun θ' ↦ localOccupancy mdp (evalParamPolicy π θ') i si ai) g θ := by
  classical
  have hg : ∀ sa : GlobalState S × GlobalAction A, ∃ gsa : GlobalParam Θ, HasGradientAt
      (fun θ' ↦ globalOccupancy mdp (evalParamPolicy π θ') sa) gsa θ := fun sa ↦ by
    simp_rw [globalOccupancy_def]
    exact hasGradientAt_policyOccupancyFlow_coord mdp.globalTransition mdp.initDist
      mdp.discount_nonneg mdp.discount_lt_one (fun θ' ↦ globalPolicy (evalParamPolicy π θ')) θ
      (fun s a ↦ differentiableAt_globalPolicy_toReal π θ s a fun j ↦ hdiff j s (a j)) sa
  choose g hg using hg
  refine ⟨∑ sa : GlobalState S × GlobalAction A,
      @ite (GlobalParam Θ) (sa.1 i = si ∧ sa.2 i = ai) (Classical.propDecidable _) (g sa) 0, ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ sa : GlobalState S × GlobalAction A, HasFDerivAt
      (fun θ' : GlobalParam Θ ↦
        @ite ℝ (sa.1 i = si ∧ sa.2 i = ai) (Classical.propDecidable _)
          (globalOccupancy mdp (evalParamPolicy π θ') sa) 0)
      (InnerProductSpace.toDual ℝ (GlobalParam Θ)
        (@ite (GlobalParam Θ) (sa.1 i = si ∧ sa.2 i = ai) (Classical.propDecidable _)
          (g sa) 0)) θ := by
    intro sa
    split_ifs
    · exact hasGradientAt_iff_hasFDerivAt.mp (hg sa)
    · simp only [map_zero]; exact hasFDerivAt_const 0 θ
  have heq : (fun θ' : GlobalParam Θ ↦ localOccupancy mdp (evalParamPolicy π θ') i si ai) =
      fun θ' : GlobalParam Θ ↦ ∑ sa : GlobalState S × GlobalAction A,
        @ite ℝ (sa.1 i = si ∧ sa.2 i = ai) (Classical.propDecidable _)
          (globalOccupancy mdp (evalParamPolicy π θ') sa) 0 := by
    ext θ'; exact localOccupancy_def mdp (evalParamPolicy π θ') i si ai
  rw [heq]
  have hsumf := HasFDerivAt.fun_sum (u := Finset.univ) fun sa _ ↦ hterm sa
  convert hsumf using 1
  rw [map_sum]

/-- Chain rule for a local utility $u_i(\lambda_i^{\pi_\theta})$:
$\nabla_\theta u_i(\lambda_i^{\pi_\theta}) = \frac{1}{1 - \gamma} \sum_{s, a}
d^{\pi_\theta}(s)\,\pi_\theta(a \mid s)\,Q_{u_i}^{\pi_\theta}(s, a)\,
\nabla_\theta \log \pi_\theta(a \mid s)$. -/
theorem hasGradientAt_localUtilityParam (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (i : Fin n) (u : (S i × A i → ℝ) → ℝ)
    (θ : GlobalParam Θ)
    (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hu : DifferentiableAt ℝ u (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)) :
    HasGradientAt
      (fun θ' ↦ u (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2))
      ((1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            (shadowQValue i u mdp (evalParamPolicy π θ) s a •
              globalScore π θ s a)) θ := by
  let r : S i × A i → ℝ := shadowReward i u mdp (evalParamPolicy π θ)
  have hcoord : ∀ p : S i × A i, HasGradientAt
      (fun θ' ↦ localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2)
      (gradient (fun θ' ↦ localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2) θ) θ := by
    intro p
    obtain ⟨g, hg⟩ := hasGradientAt_localOccupancy_coord mdp π θ hdiff i p.1 p.2
    rwa [hg.gradient]
  have hcomp := hasGradientAt_comp_eucGrad hu hcoord
  have hv := hasGradientAt_policyValue mdp.globalTransition (liftLocalReward i r) mdp.initDist
    mdp.discount_nonneg mdp.discount_lt_one (fun θ' ↦ globalPolicy (evalParamPolicy π θ')) θ
    (fun s a ↦ globalPolicy_toReal_pos _ s a fun j ↦ hpos j s (a j))
    (fun s a ↦ differentiableAt_globalPolicy_toReal π θ s a fun j ↦ hdiff j s (a j))
  have hv_sum :
      gradient (globalPolicyValue mdp.globalTransition (liftLocalReward i r) mdp.initDist
        mdp.discount_nonneg mdp.discount_lt_one ∘ fun θ' ↦ globalPolicy (evalParamPolicy π θ')) θ =
      ∑ p : S i × A i, r p •
        gradient (fun θ' ↦ localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2) θ := by
    have heq : (globalPolicyValue mdp.globalTransition (liftLocalReward i r) mdp.initDist
          mdp.discount_nonneg mdp.discount_lt_one ∘
            fun θ' ↦ globalPolicy (evalParamPolicy π θ')) =
        fun θ' ↦ ∑ p : S i × A i,
          r p * localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2 := by
      ext θ'
      change globalPolicyValue mdp.globalTransition (liftLocalReward i r) mdp.initDist
        mdp.discount_nonneg mdp.discount_lt_one (globalPolicy (evalParamPolicy π θ')) = _
      rw [globalPolicyValue_eq_sum_randPolicyValue, liftLocalReward_def, ← standardCMDP_value_eq,
        linearUtility_apply]
    have hsumg : HasGradientAt
        (fun θ' ↦ ∑ p : S i × A i, r p * localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2)
        (∑ p : S i × A i, r p •
          gradient (fun θ' ↦ localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2) θ) θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsf := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
        (hasGradientAt_iff_hasFDerivAt.mp (hcoord p)).const_mul (r p)
      convert hsf using 1
      simp only [map_sum, map_smul]
    rw [heq]
    exact hsumg.gradient
  rw [← shadowReward_def, ← hv_sum, hv.gradient] at hcomp
  convert hcomp using 1
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discountedStateOccupancy_def]
  rfl

/-- Global objective gradient `HasGradientAt` for `SafeMARLProblem.globalObjective`:
$\nabla_\theta F(\theta) = \frac{1}{1 - \gamma}\sum_{s, a} d^{\pi_\theta}(s)\,\pi_\theta(a \mid s)
\cdot \left(\frac{1}{n} \sum_{j} Q_{f_j}^{\pi_\theta}(s, a)\right)
\nabla_\theta \log \pi_\theta(a \mid s)$. -/
theorem hasGradientAt_globalObjectiveParam (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hf_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (prob.f j)
        (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2)) :
    HasGradientAt (fun θ' ↦ prob.globalObjective mdp (evalParamPolicy π θ'))
      ((1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            (((1 / (n : ℝ)) *
              ∑ j : Fin n, shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a) •
              globalScore π θ s a)) θ := by
  have hterm : ∀ j : Fin n, HasGradientAt
      (fun θ' ↦ prob.f j (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') j p.1 p.2))
      ((1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a •
              globalScore π θ s a)) θ := fun j ↦
    hasGradientAt_localUtilityParam mdp π j (prob.f j) θ hpos hdiff (hf_diff j)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsumf := ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasGradientAt_iff_hasFDerivAt.mp (hterm j))).const_smul (1 / (n : ℝ))
  have heq : (fun θ' : GlobalParam Θ ↦ prob.globalObjective mdp (evalParamPolicy π θ')) =
      (1 / (n : ℝ)) • fun θ' ↦
        ∑ j : Fin n, prob.f j (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') j p.1 p.2) := by
    ext θ'; exact SafeMARLProblem.globalObjective_def mdp prob (evalParamPolicy π θ')
  rw [heq]
  convert hsumf using 1
  rw [← map_sum, ← map_smul]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  conv_rhs =>
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  refine Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-- Global Lagrangian gradient `HasGradientAt`:
$\nabla_\theta \mathcal{L}(\theta, \mu) = \frac{1}{1 - \gamma}\sum_{s, a}
d^{\pi_\theta}(s)\,\pi_\theta(a \mid s)\,\left[\frac{1}{n} \sum_{j \in \mathcal{N}}
\left(Q_{f_j}^{\pi_\theta}(s, a) + \mu_j Q_{g_j}^{\pi_\theta}(s, a)\right)\right]
\nabla_\theta \log \pi_\theta(a \mid s)$. -/
theorem hasGradientAt_lagrangianParam (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (μ : Fin n → ℝ) (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hf_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (prob.f j)
        (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (hg_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (prob.g j)
        (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2)) :
    HasGradientAt (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ)
      ((1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            (((1 / (n : ℝ)) * ∑ j : Fin n,
              (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
                μ j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a)) •
              globalScore π θ s a)) θ := by
  have hterm : ∀ j : Fin n, HasGradientAt
      (fun θ' ↦ prob.f j (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') j p.1 p.2) +
        μ j * prob.g j (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') j p.1 p.2))
      ((1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            ((shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
              μ j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a) •
              globalScore π θ s a)) θ := fun j ↦ by
    have hf := hasGradientAt_localUtilityParam mdp π j (prob.f j) θ hpos hdiff (hf_diff j)
    have hg := hasGradientAt_localUtilityParam mdp π j (prob.g j) θ hpos hdiff (hg_diff j)
    rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
    have hadd := hf.add (hg.const_mul (μ j))
    convert hadd using 1
    rw [← map_smul, ← map_add]
    congr 1
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← add_smul]
    congr 1
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsumf := ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasGradientAt_iff_hasFDerivAt.mp (hterm j))).const_smul (1 / (n : ℝ))
  have heq : (fun θ' : GlobalParam Θ ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ) =
      (1 / (n : ℝ)) • fun θ' ↦ ∑ j : Fin n,
        (prob.f j (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') j p.1 p.2) +
          μ j * prob.g j (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') j p.1 p.2)) := by
    ext θ'
    simpa only [SafeMARLProblem.constraintValue_def, Pi.smul_apply, smul_eq_mul] using
      prob.lagrangian_eq_avg mdp (evalParamPolicy π θ') μ
  rw [heq]
  convert hsumf using 1
  rw [← map_sum, ← map_smul]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  conv_rhs =>
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  refine Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-- Coordinatewise identity for the local gradient:
$(\nabla_\theta \mathcal{L}(\theta, \mu))_i = \frac{1}{1 - \gamma} \sum_{s, a}
d^{\pi_\theta}(s)\,\pi_\theta(a \mid s)\,
\left[\frac{1}{n} \sum_{j \in \mathcal{N}} \left(Q_{f_j}^{\pi_\theta}(s, a) +
\mu_j Q_{g_j}^{\pi_\theta}(s, a)\right)\right]
\nabla_{\theta_i} \log \pi_{\theta_i}^i(a_i \mid s)$. -/
theorem gradient_lagrangianParam_apply (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (μ : Fin n → ℝ) (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hf_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (prob.f j)
        (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (hg_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (prob.g j)
        (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (i : Fin n) :
    gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ) θ i =
      (1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            (((1 / (n : ℝ)) * ∑ j : Fin n,
              (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
                μ j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a)) •
              localScore π i (θ i) s (a i)) := by
  have hgrad := hasGradientAt_lagrangianParam mdp prob π θ μ hpos hdiff hf_diff hg_diff
  have hpt := congr_fun (congr_arg WithLp.ofLp hgrad.gradient) i
  change gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ) θ i = _
  rw [hpt, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply]
  refine congr_arg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply]
  refine congr_arg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
    show (globalScore π θ s a).ofLp i = globalScore π θ s a i from rfl,
    globalScore_apply π θ s a (fun j ↦ hpos j s (a j)) (fun j ↦ hdiff j s (a j)) i]

/-- Agreement between the $i$-th block of the global Lagrangian gradient and the partial gradient
with respect to agent $i$'s local parameter $\theta_i$:
$\nabla_{\theta_i} \mathcal{L}(\theta, \mu) = (\nabla_\theta \mathcal{L}(\theta, \mu))_i$. -/
theorem gradient_lagrangianParam_local_eq_apply (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (μ : Fin n → ℝ) (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hf_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (prob.f j)
        (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (hg_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (prob.g j)
        (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (i : Fin n) :
    gradient (fun θi' ↦ prob.lagrangian mdp (evalParamPolicy π (paramUpdate θ i θi')) μ) (θ i) =
      gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ) θ i := by
  have hg := hasGradientAt_lagrangianParam mdp prob π θ μ hpos hdiff hf_diff hg_diff
  have hloc := hasGradientAt_comp_paramUpdate i hg
  rw [← hg.gradient] at hloc
  exact hloc.gradient

end PrimalGradients

section DualGradient

/-- Dual gradient identity: for fixed $\theta$,
$\mathcal{L}(\theta, \mu)$ is affine in $\mu \in \mathbb{R}^n$ with exact dual gradient
$\nabla_{\mu_i} \mathcal{L}(\theta, \mu) = G_i(\theta) / n$. -/
theorem hasGradientAt_lagrangianParam_dual (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun μ' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp)
      (WithLp.toLp 2 fun i ↦
        (1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i) μ := by
  let gradVec : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i
  have heq : (fun μ' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) =
      fun μ' : EuclideanSpace ℝ (Fin n) ↦
        prob.globalObjective mdp (evalParamPolicy π θ) +
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gradVec) μ' := by
    ext μ'
    simp only [SafeMARLProblem.lagrangian_def, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradVec]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (1 / (n : ℝ)) * (μ' i * prob.constraintValue mdp (evalParamPolicy π θ) i) =
      μ' i * ((1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i)
    ring
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gradVec).hasFDerivAt.const_add _

/-- Coordinatewise dual gradient formula
$(\nabla_\mu \mathcal{L}(\theta, \mu))_i = G_i(\theta) / n$. -/
theorem gradient_lagrangianParam_dual_apply (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (μ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ i =
      prob.constraintValue mdp (evalParamPolicy π θ) i / (n : ℝ) := by
  rw [(hasGradientAt_lagrangianParam_dual mdp prob π θ μ).gradient]
  change (1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i = _
  ring

end DualGradient

end MultiAgentLagrangianGradients

attribute [nolint defsWithUnderscore] GlobalParam ParamFactorizedPolicy eucGrad evalParamPolicy
  globalPolicyValue globalScore liftLocalReward localRewardQValue localScore paramSingle
  paramUpdate shadowQValue shadowReward

end Papers.arxiv_2305_17568
