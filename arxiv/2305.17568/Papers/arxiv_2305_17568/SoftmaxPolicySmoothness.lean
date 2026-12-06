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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linter.Style
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Soft-Max Policy Smoothness (`Proposition F.2`, `Assumption 4.2`)

Formalization of Appendix F.1 (`Proposition F.2`) and the
multi-agent factorized softmax specialization verifying `Assumption 4.2`
(`HasBoundedScoreAndSmoothUtilities`) of Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, and
Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General
Utilities* (`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.softmaxPolicy`,
  `Papers.arxiv_2305_17568.prop_F_theta_smooth_part1`,
  `Papers.arxiv_2305_17568.prop_F_theta_smooth_part2`,
  `Papers.arxiv_2305_17568.prop_F_theta_smooth_part3`: general soft-max policy parameterization
  and all three smoothness parts of Proposition F.2.
* `Papers.arxiv_2305_17568.factorizedSoftmaxPolicy`,
  `Papers.arxiv_2305_17568.softmax_hasBoundedScoreAndSmoothUtilities_of_shadowBound`,
  `Papers.arxiv_2305_17568.softmax_hasBoundedScoreAndSmoothUtilities`: multi-agent factorized
  softmax policy satisfying `HasBoundedScoreAndSmoothUtilities`.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`, Appendix F.1 (`app/appendix3.tex`, lines 37–70).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section GeneralSoftmaxParameterization

section SoftmaxDef

variable {E S A : Type*} [Fintype A] [Nonempty A]

private theorem softmax_sum_one (ψ : E → S → A → ℝ) (θ : E) (s : S) :
    ∑ a : A, ENNReal.ofReal (Real.exp (ψ θ s a) / ∑ a' : A, Real.exp (ψ θ s a')) = 1 := by
  have hp : 0 < ∑ a' : A, Real.exp (ψ θ s a') :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le hp.le),
    ← Finset.sum_div, div_self hp.ne', ENNReal.ofReal_one]

/-- General soft-max policy parameterization:
$\pi_\theta(a \mid s) = \exp(\psi(\theta; s, a)) / \sum_{a' \in \mathcal{A}}
\exp(\psi(\theta; s, a'))$. -/
def softmaxPolicy (ψ : E → S → A → ℝ) (θ : E) (s : S) : PMF A :=
  PMF.ofFintype
    (fun a : A ↦ ENNReal.ofReal (Real.exp (ψ θ s a) / ∑ a' : A, Real.exp (ψ θ s a')))
    (softmax_sum_one ψ θ s)

/-- Definitional unfolding of `softmaxPolicy`. -/
theorem softmaxPolicy_def (ψ : E → S → A → ℝ) (θ : E) (s : S) :
    softmaxPolicy ψ θ s = PMF.ofFintype
      (fun a : A ↦ ENNReal.ofReal (Real.exp (ψ θ s a) / ∑ a' : A, Real.exp (ψ θ s a')))
      (by
        have hp : 0 < ∑ a' : A, Real.exp (ψ θ s a') :=
          Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le hp.le),
          ← Finset.sum_div, div_self hp.ne', ENNReal.ofReal_one]) := (rfl)

/-- Pointwise evaluation formula for `softmaxPolicy`. -/
theorem softmaxPolicy_apply (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A) :
    softmaxPolicy ψ θ s a =
      ENNReal.ofReal (Real.exp (ψ θ s a) / ∑ a' : A, Real.exp (ψ θ s a')) := (rfl)

/-- Real-valued action probability for `softmaxPolicy`. -/
@[simp]
theorem softmaxPolicy_toReal (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A) :
    (softmaxPolicy ψ θ s a).toReal = Real.exp (ψ θ s a) / ∑ a' : A, Real.exp (ψ θ s a') :=
  ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))

/-- Strict positivity of every action probability under `softmaxPolicy`. -/
theorem softmaxPolicy_toReal_pos (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A) :
    0 < (softmaxPolicy ψ θ s a).toReal := by
  rw [softmaxPolicy_toReal]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Log-probability identity for `softmaxPolicy`:
$\log \pi_\theta(a \mid s) = \psi(\theta; s, a) - \log \sum_{a'} \exp(\psi(\theta; s, a'))$. -/
theorem log_softmaxPolicy (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A) :
    Real.log (softmaxPolicy ψ θ s a).toReal =
      ψ θ s a - Real.log (∑ a' : A, Real.exp (ψ θ s a')) := by
  rw [softmaxPolicy_toReal, Real.log_div (Real.exp_pos _).ne'
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_exp]

end SoftmaxDef

section SoftmaxCalculus

variable {E S A : Type*} [Fintype A] [Nonempty A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem abs_curry_le_norm {S' A' : Type*} [Fintype S'] [Fintype A']
    (v : S' × A' → ℝ) (s : S') (a : A') : |Function.curry v s a| ≤ ‖v‖ := by
  simpa only [Function.curry_apply, Real.norm_eq_abs] using norm_le_pi_norm v (s, a)

private theorem localOccL2Norm_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    localOccL2Norm v ≤ ∑ p : ι, |v p| := by
  rw [localOccL2Norm_def]
  refine (Real.sqrt_le_sqrt ?_).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  simp_rw [← sq_abs (v _)]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private theorem abs_randPolicyQValue_sub_policy_le {S' A' : Type*} [Fintype S'] [Fintype A']
    (P : S' → A' → PMF S') (r : S' → A' → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {B_r C : ℝ} (hBr : 0 ≤ B_r) (hr : ∀ s a, |r s a| ≤ B_r) (π₁ π₂ : S' → PMF A')
    (hπ : ∀ s, ∑ a : A', |(π₁ s a).toReal - (π₂ s a).toReal| ≤ C) (s : S') (a : A') :
    |ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₁ (s, a) -
        ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s, a)| ≤
      γ * B_r * C / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let μa : S' → ℝ := fun s' ↦ (P s a s').toReal
  let ρ₁ := ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μa π₁
  rw [ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal,
    ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal,
    ProbabilityTheory.bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [abs_mul, abs_of_nonneg hγ₀,
    ProbabilityTheory.sum_mul_randPolicyValue_sub_eq P r hγ₀ hγ₁ μa π₁ π₂]
  have hrow : ∀ s'', |∑ a'' : A', ρ₁ s'' * ((π₁ s'' a'').toReal - (π₂ s'' a'').toReal) *
      ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s'', a'')| ≤
      ρ₁ s'' * (B_r / (1 - γ) * C) := fun s'' ↦ by
    have hρ := ProbabilityTheory.stateOccupancy_nonneg P hγ₀ hγ₁
      (μ := μa) (fun _ ↦ ENNReal.toReal_nonneg) π₁ s''
    calc
      |∑ a'' : A', ρ₁ s'' * ((π₁ s'' a'').toReal - (π₂ s'' a'').toReal) *
          ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s'', a'')|
        ≤ ∑ a'' : A', |ρ₁ s'' * ((π₁ s'' a'').toReal - (π₂ s'' a'').toReal) *
            ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s'', a'')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a'' : A', ρ₁ s'' * |(π₁ s'' a'').toReal - (π₂ s'' a'').toReal| *
            (B_r / (1 - γ)) := by
          refine Finset.sum_le_sum fun a'' _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hρ]
          exact mul_le_mul_of_nonneg_left
            (ProbabilityTheory.abs_randPolicyQValue_le P r hγ₀ hγ₁ π₂ hr s'' a'')
            (mul_nonneg hρ (abs_nonneg _))
      _ = ρ₁ s'' * (B_r / (1 - γ)) * ∑ a'' : A', |(π₁ s'' a'').toReal - (π₂ s'' a'').toReal| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ρ₁ s'' * (B_r / (1 - γ) * C) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hπ s'') (div_nonneg hBr h1γ.le)) hρ
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s'' _ ↦ hrow s'')) hγ₀).trans_eq ?_
  rw [← Finset.sum_mul, ProbabilityTheory.sum_stateOccupancy P hγ₀ hγ₁ μa π₁,
    show ∑ s', μa s' = 1 from PMF.sum_toReal_eq_one (P s a)]
  field_simp [h1γ.ne']

private theorem norm_sum_smul_le {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : ι → ℝ) (v : ι → F) {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖∑ i : ι, c i • v i‖ ≤ (∑ i : ι, |c i|) * C :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)

private theorem norm_sum_mul_smul_le {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (w q : ι → ℝ) (v : ι → F) {W Qb Vb : ℝ}
    (hw : ∑ i : ι, |w i| ≤ W) (hq : ∀ i, |q i| ≤ Qb) (hv : ∀ i, ‖v i‖ ≤ Vb)
    (hQb : 0 ≤ Qb) (hVb : 0 ≤ Vb) :
    ‖∑ i : ι, (w i * q i) • v i‖ ≤ W * (Qb * Vb) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hq i) (hv i) (norm_nonneg _) hQb)
      (abs_nonneg _)).trans ((by rw [← Finset.sum_mul] :
        ∑ i : ι, |w i| * (Qb * Vb) = (∑ i : ι, |w i|) * (Qb * Vb)).trans_le
        (mul_le_mul_of_nonneg_right hw (mul_nonneg hQb hVb))))

/-- Gradient of the log-softmax policy:
$\nabla_\theta \log \pi_\theta(a \mid s) = \nabla_\theta \psi(\theta; s, a) -
\sum_{a'} \pi_\theta(a' \mid s)\,\nabla_\theta \psi(\theta; s, a')$. -/
theorem hasGradientAt_log_softmaxPolicy (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A)
    (hdiff : ∀ a', DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a') θ) :
    HasGradientAt (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal)
      (gradient (fun θ' ↦ ψ θ' s a) θ -
        ∑ a' : A, (softmaxPolicy ψ θ s a').toReal • gradient (fun θ' ↦ ψ θ' s a') θ) θ := by
  let Z : E → ℝ := fun θ' ↦ ∑ a' : A, Real.exp (ψ θ' s a')
  have hZ_pos : 0 < Z θ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ_grad : HasGradientAt Z
      (∑ a' : A, Real.exp (ψ θ s a') • gradient (fun θ' ↦ ψ θ' s a') θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun a' _ ↦ hasGradientAt_iff_hasFDerivAt.mp
      (HasDerivAt.comp_hasGradientAt (Real.hasDerivAt_exp _) (hdiff a').hasGradientAt)
  have hlogZ : HasGradientAt (fun θ' ↦ Real.log (Z θ'))
      (∑ a' : A, (softmaxPolicy ψ θ s a').toReal • gradient (fun θ' ↦ ψ θ' s a') θ) θ := by
    have hc := HasDerivAt.comp_hasGradientAt (Real.hasDerivAt_log hZ_pos.ne') hZ_grad
    change HasGradientAt (fun θ' ↦ Real.log (Z θ')) _ θ at hc
    rwa [Finset.smul_sum, show (fun a' : A ↦
      (Z θ)⁻¹ • (Real.exp (ψ θ s a') • gradient (fun θ' ↦ ψ θ' s a') θ)) =
      fun a' : A ↦ (softmaxPolicy ψ θ s a').toReal • gradient (fun θ' ↦ ψ θ' s a') θ from
      funext fun a' ↦ by rw [smul_smul, softmaxPolicy_toReal, inv_mul_eq_div]] at hc
  rw [show (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) = fun θ' ↦ ψ θ' s a - Real.log (Z θ')
      from funext fun θ' ↦ log_softmaxPolicy ψ θ' s a, hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hdiff a).hasGradientAt.hasFDerivAt.sub hlogZ.hasFDerivAt

/-- Exact formula for `gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ`. -/
theorem gradient_log_softmaxPolicy (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A)
    (hdiff : ∀ a', DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a') θ) :
    gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ =
      gradient (fun θ' ↦ ψ θ' s a) θ -
        ∑ a' : A, (softmaxPolicy ψ θ s a').toReal • gradient (fun θ' ↦ ψ θ' s a') θ :=
  (hasGradientAt_log_softmaxPolicy ψ θ s a hdiff).gradient

/-- Gradient of the action probability `(softmaxPolicy ψ θ' s a).toReal`. -/
theorem hasGradientAt_softmaxPolicy_toReal (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A)
    (hdiff : ∀ a', DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a') θ) :
    HasGradientAt (fun θ' ↦ (softmaxPolicy ψ θ' s a).toReal)
      ((softmaxPolicy ψ θ s a).toReal •
        (gradient (fun θ' ↦ ψ θ' s a) θ -
          ∑ a' : A, (softmaxPolicy ψ θ s a').toReal • gradient (fun θ' ↦ ψ θ' s a') θ)) θ := by
  have hc := HasDerivAt.comp_hasGradientAt (Real.hasDerivAt_exp _)
    (hasGradientAt_log_softmaxPolicy ψ θ s a hdiff)
  rw [Real.exp_log (softmaxPolicy_toReal_pos ψ θ s a)] at hc
  exact hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ' ↦ (Real.exp_log (softmaxPolicy_toReal_pos ψ θ' s a)).symm)

/-- Differentiability of `(softmaxPolicy ψ θ' s a).toReal` at `θ`. -/
theorem differentiableAt_softmaxPolicy_toReal (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A)
    (hdiff : ∀ a', DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a') θ) :
    DifferentiableAt ℝ (fun θ' ↦ (softmaxPolicy ψ θ' s a).toReal) θ :=
  (hasGradientAt_softmaxPolicy_toReal ψ θ s a hdiff).differentiableAt

private theorem norm_gradient_log_softmaxPolicy_le (ψ : E → S → A → ℝ) (θ : E) (s : S) (a : A)
    {ℓψ₁ : ℝ} (hdiff : ∀ a', DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a') θ)
    (hψ₁ : ∀ a', ‖gradient (fun θ' ↦ ψ θ' s a') θ‖ ≤ ℓψ₁) :
    ‖gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ‖ ≤ 2 * ℓψ₁ := by
  rw [gradient_log_softmaxPolicy ψ θ s a hdiff]
  have hsum : ‖∑ a' : A, (softmaxPolicy ψ θ s a').toReal • gradient (fun θ' ↦ ψ θ' s a') θ‖ ≤
      ℓψ₁ := (norm_sum_smul_le _ _ hψ₁).trans_eq (by
    simp_rw [abs_of_nonneg ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one, one_mul])
  linarith [norm_sub_le (gradient (fun θ' ↦ ψ θ' s a) θ)
    (∑ a' : A, (softmaxPolicy ψ θ s a').toReal • gradient (fun θ' ↦ ψ θ' s a') θ), hψ₁ a]

private theorem norm_cov_softmax_le {F B : Type*} [Fintype B] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (p : B → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : B, p a = 1)
    (X : B → F) {C : ℝ} (hX : ∀ a, ‖X a‖ ≤ C) (v : F) :
    ‖∑ a : B, (p a * ⟪X a - ∑ a', p a' • X a', v⟫_ℝ) • (X a - ∑ a', p a' • X a')‖ ≤
      C ^ 2 * ‖v‖ := by
  let Xbar : F := ∑ a' : B, p a' • X a'
  let cov : F := ∑ a : B, (p a * ⟪X a - Xbar, v⟫_ℝ) • (X a - Xbar)
  change ‖cov‖ ≤ C ^ 2 * ‖v‖
  have hvar : ∀ w : F, ∑ a : B, (Real.sqrt (p a) * ⟪X a - Xbar, w⟫_ℝ) ^ 2 ≤
      C ^ 2 * ‖w‖ ^ 2 := fun w ↦ by
    simp_rw [mul_pow, Real.sq_sqrt (hp_nn _)]
    have hmean : ∑ a : B, p a * ⟪X a, w⟫_ℝ = ⟪Xbar, w⟫_ℝ := by
      dsimp only [Xbar]; rw [sum_inner]; simp_rw [real_inner_smul_left]
    rw [show ∑ a : B, p a * ⟪X a - Xbar, w⟫_ℝ ^ 2 = ∑ a : B,
          (p a * ⟪X a, w⟫_ℝ ^ 2 - 2 * ⟪Xbar, w⟫_ℝ * (p a * ⟪X a, w⟫_ℝ) + p a * ⟪Xbar, w⟫_ℝ ^ 2)
        from Finset.sum_congr rfl fun a _ ↦ by rw [inner_sub_left]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hmean, hp_sum, show (∑ a : B, p a * ⟪X a, w⟫_ℝ ^ 2) - 2 * ⟪Xbar, w⟫_ℝ * ⟪Xbar, w⟫_ℝ +
        1 * ⟪Xbar, w⟫_ℝ ^ 2 = (∑ a : B, p a * ⟪X a, w⟫_ℝ ^ 2) - ⟪Xbar, w⟫_ℝ ^ 2 by ring]
    refine (sub_le_self _ (sq_nonneg _)).trans ((Finset.sum_le_sum fun a _ ↦ by
      simpa only [sq_abs] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm (X a) w).trans (mul_le_mul_of_nonneg_right (hX a)
          (norm_nonneg w))) 2) (hp_nn a)).trans_eq (by
      rw [← Finset.sum_mul, hp_sum, one_mul, mul_pow]))
  have hinner : ⟪cov, cov⟫_ℝ = ∑ a : B,
      (Real.sqrt (p a) * ⟪X a - Xbar, v⟫_ℝ) * (Real.sqrt (p a) * ⟪X a - Xbar, cov⟫_ℝ) := by
    dsimp only [cov]; rw [sum_inner]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [real_inner_smul_left, ← mul_assoc, mul_right_comm (Real.sqrt (p a)),
        Real.mul_self_sqrt (hp_nn a)]
  have hsq : ‖cov‖ ^ 2 ≤ C ^ 2 * ‖v‖ * ‖cov‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
      rw [← real_inner_self_eq_norm_sq, hinner]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ((mul_le_mul (hvar v)
        (hvar cov) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq (by ring)))
  by_cases h0 : cov = 0
  · rw [h0, norm_zero]; positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (norm_pos_iff.mpr h0)

private theorem norm_fderiv_gradient_log_softmaxPolicy_le (ψ : E → S → A → ℝ) (θ : E) (s : S)
    (a : A) {ℓψ₁ ℓψ₂ : ℝ} (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff : ∀ θ' a', DifferentiableAt ℝ (fun θ'' ↦ ψ θ'' s a') θ')
    (hgrad_diff : ∀ a', DifferentiableAt ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a') θ') θ)
    (hψ₁ : ∀ a', ‖gradient (fun θ' ↦ ψ θ' s a') θ‖ ≤ ℓψ₁)
    (hψ₂ : ∀ a', ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a') θ') θ‖ ≤ ℓψ₂) :
    DifferentiableAt ℝ
        (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ') θ ∧
      ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ')
        θ‖ ≤ 2 * (ℓψ₂ + ℓψ₁ ^ 2) := by
  let p : E → A → ℝ := fun θ' a' ↦ (softmaxPolicy ψ θ' s a').toReal
  let g : A → E → E := fun a' θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a') θ'
  let H : A → E →L[ℝ] E := fun a' ↦ fderiv ℝ (g a') θ
  let Xbar : E := ∑ a' : A, p θ a' • g a' θ
  let D : E →L[ℝ] E := H a - ∑ a' : A,
    (p θ a' • H a' + (InnerProductSpace.toDual ℝ E (p θ a' • (g a' θ - Xbar))).smulRight (g a' θ))
  have hD : HasFDerivAt
      (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ') D θ := by
    rw [show (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ') =
        fun θ' ↦ g a θ' - ∑ a' : A, p θ' a' • g a' θ' from
      funext fun θ' ↦ gradient_log_softmaxPolicy ψ θ' s a (hdiff θ')]
    exact (hgrad_diff a).hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun a' _ ↦
      (hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_softmaxPolicy_toReal ψ θ s a' (hdiff θ))).fun_smul
        (hgrad_diff a').hasFDerivAt)
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound D (by positivity) fun v ↦ ?_
  have hcent : ∑ a' : A, p θ a' • (g a' θ - Xbar) = 0 := by
    dsimp only [p, Xbar]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, PMF.sum_toReal_eq_one, one_smul,
      sub_self]
  have hsc : ∑ a' : A, p θ a' * ⟪g a' θ - Xbar, v⟫_ℝ = 0 := by
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using
      congr_arg (fun u ↦ ⟪u, v⟫_ℝ) hcent
  have hcov_eq : ∑ a' : A, (p θ a' * ⟪g a' θ - Xbar, v⟫_ℝ) • g a' θ =
      ∑ a' : A, (p θ a' * ⟪g a' θ - Xbar, v⟫_ℝ) • (g a' θ - Xbar) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsc, zero_smul, sub_zero]
  have hDv : D v = H a v - ∑ a' : A, p θ a' • H a' v -
      ∑ a' : A, (p θ a' * ⟪g a' θ - Xbar, v⟫_ℝ) • (g a' θ - Xbar) := by
    dsimp only [D]; simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, Finset.sum_add_distrib]
    rw [hcov_eq]; abel
  have h1 : ‖H a v‖ ≤ ℓψ₂ * ‖v‖ := (ContinuousLinearMap.le_opNorm (H a) v).trans
    (mul_le_mul_of_nonneg_right (hψ₂ a) (norm_nonneg v))
  have h2 : ‖∑ a' : A, p θ a' • H a' v‖ ≤ ℓψ₂ * ‖v‖ :=
    (norm_sum_smul_le (p θ) (fun a' ↦ H a' v) fun a' ↦
      (ContinuousLinearMap.le_opNorm (H a') v).trans
        (mul_le_mul_of_nonneg_right (hψ₂ a') (norm_nonneg v))).trans_eq (by
      dsimp only [p]
      simp_rw [abs_of_nonneg ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one, one_mul])
  have h3 := norm_cov_softmax_le (p θ) (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one _)
    (fun a' ↦ g a' θ) hψ₁ v
  rw [hDv]
  calc ‖H a v - ∑ a' : A, p θ a' • H a' v -
          ∑ a' : A, (p θ a' * ⟪g a' θ - Xbar, v⟫_ℝ) • (g a' θ - Xbar)‖
      ≤ ‖H a v‖ + ‖∑ a' : A, p θ a' • H a' v‖ +
          ‖∑ a' : A, (p θ a' * ⟪g a' θ - Xbar, v⟫_ℝ) • (g a' θ - Xbar)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ℓψ₂ * ‖v‖ + ℓψ₂ * ‖v‖ + ℓψ₁ ^ 2 * ‖v‖ := add_le_add (add_le_add h1 h2) h3
    _ ≤ 2 * (ℓψ₂ + ℓψ₁ ^ 2) * ‖v‖ := by nlinarith [sq_nonneg ℓψ₁, norm_nonneg v]

private theorem sum_abs_softmaxPolicy_sub_le (ψ : E → S → A → ℝ) {ℓψ₁ : ℝ} (s : S) (θ₁ θ₂ : E)
    (hdiff : ∀ θ a', DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a') θ)
    (hψ₁ : ∀ θ a', ‖gradient (fun θ' ↦ ψ θ' s a') θ‖ ≤ ℓψ₁) :
    ∑ a : A, |(softmaxPolicy ψ θ₁ s a).toReal - (softmaxPolicy ψ θ₂ s a).toReal| ≤
      2 * ℓψ₁ * ‖θ₁ - θ₂‖ := by
  let ε : A → ℝ := fun a ↦
    if 0 ≤ (softmaxPolicy ψ θ₁ s a).toReal - (softmaxPolicy ψ θ₂ s a).toReal then 1 else -1
  let φ : E → ℝ := fun θ' ↦ ∑ a : A, ε a * (softmaxPolicy ψ θ' s a).toReal
  have hdiff_φ : ∀ θ' : E, DifferentiableAt ℝ φ θ' ∧ ‖fderiv ℝ φ θ'‖ ≤ 2 * ℓψ₁ := fun θ' ↦ by
    have hgrad : HasGradientAt φ
        (∑ a : A, (ε a * (softmaxPolicy ψ θ' s a).toReal) •
          gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ') θ' := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        (hasGradientAt_iff_hasFDerivAt.mp
          (hasGradientAt_softmaxPolicy_toReal ψ θ' s a (hdiff θ'))).const_mul (ε a) using 1
      simp_rw [map_sum, map_smul, smul_smul, gradient_log_softmaxPolicy ψ θ' s _ (hdiff θ')]
    refine ⟨hgrad.differentiableAt, ?_⟩
    rw [← TauCeti.norm_gradient_eq_norm_fderiv, hgrad.gradient]
    refine (norm_sum_smul_le _ _ fun a ↦
      norm_gradient_log_softmaxPolicy_le ψ θ' s a (hdiff θ') (hψ₁ θ')).trans_eq ?_
    simp_rw [abs_mul, show ∀ a, |ε a| = 1 from fun a ↦ by dsimp only [ε]; split_ifs <;> norm_num,
      one_mul, abs_of_nonneg ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one, one_mul]
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun θ' _ ↦ (hdiff_φ θ').1)
    (fun θ' _ ↦ (hdiff_φ θ').2) (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  rw [show ∑ a : A, |(softmaxPolicy ψ θ₁ s a).toReal - (softmaxPolicy ψ θ₂ s a).toReal| =
      φ θ₁ - φ θ₂ from by
    dsimp only [φ]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [ε]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hmv)

omit [Nonempty A] in
private theorem hasGradientAt_comp_policyOccupancyFlow {S : Type*} [Fintype S]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : E → S → PMF A) (θ : E) (f : (S × A → ℝ) → ℝ)
    (hpos : ∀ s a, 0 < (π θ s a).toReal)
    (hdiff : ∀ s a, DifferentiableAt ℝ (fun θ' ↦ (π θ' s a).toReal) θ)
    (hf_diff : DifferentiableAt ℝ f
      (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ))) :
    HasGradientAt
      (fun θ' ↦ f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ')))
      (∑ sa : S × A,
        (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ) sa *
          ProbabilityTheory.randPolicyQValue P
            (Function.curry (eucGrad f
              (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) (π θ))))
            hγ₀ hγ₁ (π θ) sa) •
          gradient (fun θ' ↦ Real.log (π θ' sa.1 sa.2).toReal) θ) θ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let flow := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
  have hcoord : ∀ sa : S × A,
      HasGradientAt (fun θ' ↦ flow (π θ') sa) (gradient (fun θ' ↦ flow (π θ') sa) θ) θ :=
    fun sa ↦ by
      obtain ⟨g, hg⟩ := hasGradientAt_policyOccupancyFlow_coord P ρ hγ₀ hγ₁ π θ hdiff sa
      rwa [hg.gradient]
  have hcomp := hasGradientAt_comp_eucGrad (lam := fun θ' ↦ flow (π θ')) hf_diff hcoord
  have hv_sum := gradient_policyValue_eq_sum_euc P (Function.curry (eucGrad f (flow (π θ))))
    ρ hγ₀ hγ₁ π θ hdiff
  have hv := (hasGradientAt_policyValue P (Function.curry (eucGrad f (flow (π θ))))
    ρ hγ₀ hγ₁ π θ hpos hdiff).gradient
  convert hcomp using 1
  simp_rw [Function.curry_apply, Prod.mk.eta] at hv_sum
  rw [← hv_sum, hv, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ProbabilityTheory.policyOccupancyFlow_apply, smul_smul, smul_smul, smul_smul]
  dsimp only [flow]; congr 1; field_simp [h1γ.ne']

/-- **Proposition F.2, Part I**: under bounded first and second
derivatives of $\psi$, the softmax policy has bounded score $\|\nabla_\theta \log \pi_\theta\|
\le 2\ell_{\psi,1}$, bounded score Hessian $\|\nabla_\theta^2 \log \pi_\theta\| \le
2(\ell_{\psi,2} + \ell_{\psi,1}^2)$ (with Lipschitz score gradient), and bounded objective
gradient $\|\nabla_\theta f(\lambda^{\pi_\theta})\| \le 2\ell_{\psi,1}\ell_{f,1} /
(1 - \gamma)^2$. -/
theorem prop_F_theta_smooth_part1 {S : Type*} [Fintype S]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : E → S → A → ℝ) {ℓψ₁ ℓψ₂ : ℝ} (hℓψ₁ : 0 ≤ ℓψ₁) (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff_ψ : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a) θ)
    (hgrad_diff : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a) θ') θ)
    (hψ₁ : ∀ θ s a, ‖gradient (fun θ' ↦ ψ θ' s a) θ‖ ≤ ℓψ₁)
    (hψ₂ : ∀ θ s a, ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a) θ') θ‖ ≤ ℓψ₂)
    (f : (S × A → ℝ) → ℝ) {ℓf₁ : ℝ} (hℓf₁ : 0 ≤ ℓf₁)
    (hf_diff : ∀ lam ∈ localOccupancySubsimplex S A γ, DifferentiableAt ℝ f lam)
    (hf_bd : ∀ lam ∈ localOccupancySubsimplex S A γ, ‖eucGrad f lam‖ ≤ ℓf₁) :
    (∀ (θ : E) (s : S) (a : A),
      ‖gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ‖ ≤ 2 * ℓψ₁) ∧
    (∀ (θ : E) (s : S) (a : A),
      DifferentiableAt ℝ
        (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ') θ ∧
      ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ')
        θ‖ ≤ 2 * (ℓψ₂ + ℓψ₁ ^ 2)) ∧
    (∀ (θ₁ θ₂ : E) (s : S) (a : A),
      ‖gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ₁ -
          gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ₂‖ ≤
        2 * (ℓψ₂ + ℓψ₁ ^ 2) * ‖θ₁ - θ₂‖) ∧
    (∀ θ : E,
      DifferentiableAt ℝ (fun θ' ↦ f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s' ↦ (ρ s').toReal) (softmaxPolicy ψ θ'))) θ ∧
      ‖gradient (fun θ' ↦ f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s' ↦ (ρ s').toReal) (softmaxPolicy ψ θ'))) θ‖ ≤
        2 * ℓψ₁ * ℓf₁ / (1 - γ) ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hscore : ∀ θ s a, ‖gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ‖ ≤
      2 * ℓψ₁ := fun θ s a ↦ norm_gradient_log_softmaxPolicy_le ψ θ s a (hdiff_ψ θ s) (hψ₁ θ s)
  have hhess : ∀ θ s a, DifferentiableAt ℝ
        (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ') θ ∧
      ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ Real.log (softmaxPolicy ψ θ'' s a).toReal) θ')
        θ‖ ≤ 2 * (ℓψ₂ + ℓψ₁ ^ 2) := fun θ s a ↦
    norm_fderiv_gradient_log_softmaxPolicy_le ψ θ s a hℓψ₂ (fun θ' a' ↦ hdiff_ψ θ' s a')
      (fun a' ↦ hgrad_diff θ s a') (fun a' ↦ hψ₁ θ s a') (fun a' ↦ hψ₂ θ s a')
  refine ⟨hscore, hhess, fun θ₁ θ₂ s a ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun θ' _ ↦ (hhess θ' s a).1) (fun θ' _ ↦ (hhess θ' s a).2)
    (Set.mem_univ θ₂) (Set.mem_univ θ₁), fun θ ↦ ?_⟩
  let lam := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal)
    (softmaxPolicy ψ θ)
  have hlam_nn : ∀ sa, 0 ≤ lam sa :=
    (ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
      (μ := fun s' ↦ (ρ s').toReal) (fun _ ↦ ENNReal.toReal_nonneg) (softmaxPolicy ψ θ)).nonneg
  have hlam_sum : ∑ sa : S × A, lam sa = (1 - γ)⁻¹ := by
    rw [ProbabilityTheory.sum_policyOccupancyFlow P hγ₀ hγ₁ _ _, PMF.sum_toReal_eq_one, one_div]
  have hmem : lam ∈ localOccupancySubsimplex S A γ :=
    mem_localOccupancySubsimplex_iff.mpr ⟨hlam_nn, hlam_sum.le⟩
  have hgrad := hasGradientAt_comp_policyOccupancyFlow P ρ hγ₀ hγ₁ (softmaxPolicy ψ) θ f
    (fun s a ↦ softmaxPolicy_toReal_pos ψ θ s a)
    (fun s a ↦ differentiableAt_softmaxPolicy_toReal ψ θ s a (hdiff_ψ θ s)) (hf_diff lam hmem)
  refine ⟨hgrad.differentiableAt, ?_⟩
  rw [hgrad.gradient]
  refine (norm_sum_mul_smul_le lam _ _
    (by simp_rw [abs_of_nonneg (hlam_nn _), hlam_sum]; exact le_rfl)
    (fun sa ↦ ProbabilityTheory.abs_randPolicyQValue_le P _ hγ₀ hγ₁ _
      (fun s a ↦ (abs_curry_le_norm (eucGrad f lam) s a).trans (hf_bd lam hmem)) sa.1 sa.2)
    (fun sa ↦ hscore θ sa.1 sa.2) (div_nonneg hℓf₁ h1γ.le) (by positivity)).trans_eq
    (by field_simp [h1γ.ne'])

/-- **Proposition F.2, Part II**: $\ell_1$-Lipschitzness of the
occupancy measure $\theta \mapsto \lambda^{\pi_\theta}$ with constant
$2\ell_{\psi,1} / (1 - \gamma)^2$. -/
theorem prop_F_theta_smooth_part2 {S : Type*} [Fintype S]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : E → S → A → ℝ) {ℓψ₁ : ℝ}
    (hdiff_ψ : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a) θ)
    (hψ₁ : ∀ θ s a, ‖gradient (fun θ' ↦ ψ θ' s a) θ‖ ≤ ℓψ₁) (θ₁ θ₂ : E) :
    ∑ sa : S × A,
        |ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
            (softmaxPolicy ψ θ₁) sa -
          ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
            (softmaxPolicy ψ θ₂) sa| ≤
      2 * ℓψ₁ / (1 - γ) ^ 2 * ‖θ₁ - θ₂‖ := by
  have h1 := ProbabilityTheory.sum_abs_policyOccupancyFlow_sub_le P hγ₀ hγ₁
    (μ := fun s ↦ (ρ s).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun s ↦ sum_abs_softmaxPolicy_sub_le ψ s θ₁ θ₂ (fun θ a' ↦ hdiff_ψ θ s a')
      (fun θ a' ↦ hψ₁ θ s a'))
  rw [PMF.sum_toReal_eq_one, one_mul] at h1; exact h1.trans_eq (by ring)

private theorem prop_F_theta_smooth_part3_l1 {S : Type*} [Fintype S]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : E → S → A → ℝ) {ℓψ₁ ℓψ₂ : ℝ} (hℓψ₁ : 0 ≤ ℓψ₁) (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff_ψ : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a) θ)
    (hgrad_diff : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a) θ') θ)
    (hψ₁ : ∀ θ s a, ‖gradient (fun θ' ↦ ψ θ' s a) θ‖ ≤ ℓψ₁)
    (hψ₂ : ∀ θ s a, ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a) θ') θ‖ ≤ ℓψ₂)
    (f : (S × A → ℝ) → ℝ) {ℓf₁ ℓf₂ : ℝ} (hℓf₁ : 0 ≤ ℓf₁) (hℓf₂ : 0 ≤ ℓf₂)
    (hf_diff : ∀ lam ∈ localOccupancySubsimplex S A γ, DifferentiableAt ℝ f lam)
    (hf_bd : ∀ lam ∈ localOccupancySubsimplex S A γ, ‖eucGrad f lam‖ ≤ ℓf₁)
    (hf_lip : ∀ lam₁ ∈ localOccupancySubsimplex S A γ, ∀ lam₂ ∈ localOccupancySubsimplex S A γ,
      ‖eucGrad f lam₁ - eucGrad f lam₂‖ ≤ ℓf₂ * ∑ sa : S × A, |lam₁ sa - lam₂ sa|)
    (θ₁ θ₂ : E) :
    ‖gradient (fun θ' ↦ f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s' ↦ (ρ s').toReal) (softmaxPolicy ψ θ'))) θ₁ -
      gradient (fun θ' ↦ f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s' ↦ (ρ s').toReal) (softmaxPolicy ψ θ'))) θ₂‖ ≤
      (4 * ℓf₂ * ℓψ₁ ^ 2 / (1 - γ) ^ 4 + 8 * ℓψ₁ ^ 2 * ℓf₁ / (1 - γ) ^ 3 +
        2 * ℓf₁ * (ℓψ₂ + ℓψ₁ ^ 2) / (1 - γ) ^ 2) * ‖θ₁ - θ₂‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hpart1 := prop_F_theta_smooth_part1 P ρ hγ₀ hγ₁ ψ hℓψ₁ hℓψ₂ hdiff_ψ hgrad_diff hψ₁ hψ₂
    f hℓf₁ hf_diff hf_bd
  let lam := fun θ ↦ ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal)
    (softmaxPolicy ψ θ)
  have hlam_nn : ∀ θ sa, 0 ≤ lam θ sa := fun θ ↦
    (ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
      (fun _ ↦ ENNReal.toReal_nonneg) (softmaxPolicy ψ θ)).nonneg
  have hlam_sum : ∀ θ, ∑ sa : S × A, lam θ sa = (1 - γ)⁻¹ := fun θ ↦ by
    rw [ProbabilityTheory.sum_policyOccupancyFlow P hγ₀ hγ₁ _ _, PMF.sum_toReal_eq_one, one_div]
  have hmem : ∀ θ, lam θ ∈ localOccupancySubsimplex S A γ :=
    fun θ ↦ mem_localOccupancySubsimplex_iff.mpr ⟨hlam_nn θ, (hlam_sum θ).le⟩
  let r₁ := Function.curry (eucGrad f (lam θ₁))
  let r₂ := Function.curry (eucGrad f (lam θ₂))
  let Q₁ := ProbabilityTheory.randPolicyQValue P r₁ hγ₀ hγ₁ (softmaxPolicy ψ θ₁)
  let Q₂ := ProbabilityTheory.randPolicyQValue P r₂ hγ₀ hγ₁ (softmaxPolicy ψ θ₂)
  let Q₁₂ := ProbabilityTheory.randPolicyQValue P r₂ hγ₀ hγ₁ (softmaxPolicy ψ θ₁)
  let sc := fun θ s a ↦ gradient (fun θ' ↦ Real.log (softmaxPolicy ψ θ' s a).toReal) θ
  have hgr : ∀ θ, gradient (fun θ' ↦ f (lam θ')) θ =
      ∑ sa : S × A, (lam θ sa * ProbabilityTheory.randPolicyQValue P
        (Function.curry (eucGrad f (lam θ))) hγ₀ hγ₁ (softmaxPolicy ψ θ) sa) •
        sc θ sa.1 sa.2 := fun θ ↦
    (hasGradientAt_comp_policyOccupancyFlow P ρ hγ₀ hγ₁ (softmaxPolicy ψ) θ f
      (fun s a ↦ softmaxPolicy_toReal_pos ψ θ s a)
      (fun s a ↦ differentiableAt_softmaxPolicy_toReal ψ θ s a (hdiff_ψ θ s))
      (hf_diff _ (hmem θ))).gradient
  rw [hgr θ₁, hgr θ₂, ← Finset.sum_sub_distrib]
  let T₁ : S × A → E := fun sa ↦ ((lam θ₁ sa - lam θ₂ sa) * Q₁ sa) • sc θ₁ sa.1 sa.2
  let T₂ : S × A → E := fun sa ↦ (lam θ₂ sa * (Q₁ sa - Q₁₂ sa)) • sc θ₁ sa.1 sa.2
  let T₃ : S × A → E := fun sa ↦ (lam θ₂ sa * (Q₁₂ sa - Q₂ sa)) • sc θ₁ sa.1 sa.2
  let T₄ : S × A → E := fun sa ↦ (lam θ₂ sa * Q₂ sa) • (sc θ₁ sa.1 sa.2 - sc θ₂ sa.1 sa.2)
  have hsplit : ∑ sa : S × A, ((lam θ₁ sa * Q₁ sa) • sc θ₁ sa.1 sa.2 -
        (lam θ₂ sa * Q₂ sa) • sc θ₂ sa.1 sa.2) =
      ∑ sa : S × A, T₁ sa +
        (∑ sa : S × A, T₂ sa + (∑ sa : S × A, T₃ sa + ∑ sa : S × A, T₄ sa)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun sa _ ↦ by
      dsimp only [T₁, T₂, T₃, T₄]; simp only [sub_mul, mul_sub, sub_smul, smul_sub]; abel
  have hr_bd : ∀ θ s a, |Function.curry (eucGrad f (lam θ)) s a| ≤ ℓf₁ :=
    fun θ s a ↦ (abs_curry_le_norm (eucGrad f (lam θ)) s a).trans (hf_bd _ (hmem θ))
  have hlam_l1 := prop_F_theta_smooth_part2 P ρ hγ₀ hγ₁ ψ hdiff_ψ hψ₁ θ₁ θ₂
  have hlam_w : ∑ sa : S × A, |lam θ₂ sa| ≤ (1 - γ)⁻¹ := by
    simp_rw [abs_of_nonneg (hlam_nn θ₂ _), hlam_sum θ₂]; exact le_rfl
  have hT₁ : ‖∑ sa : S × A, T₁ sa‖ ≤ 4 * ℓψ₁ ^ 2 * ℓf₁ / (1 - γ) ^ 3 * ‖θ₁ - θ₂‖ :=
    (norm_sum_mul_smul_le (fun sa ↦ lam θ₁ sa - lam θ₂ sa) _ _ hlam_l1
      (fun sa ↦ ProbabilityTheory.abs_randPolicyQValue_le P _ hγ₀ hγ₁ _ (hr_bd θ₁) sa.1 sa.2)
      (fun sa ↦ hpart1.1 θ₁ sa.1 sa.2) (div_nonneg hℓf₁ h1γ.le) (by positivity)).trans_eq
      (by field_simp [h1γ.ne']; ring)
  have hT₂ : ‖∑ sa : S × A, T₂ sa‖ ≤ 4 * ℓf₂ * ℓψ₁ ^ 2 / (1 - γ) ^ 4 * ‖θ₁ - θ₂‖ := by
    have hQ12 : ∀ sa : S × A, |Q₁ sa - Q₁₂ sa| ≤
        ℓf₂ * (2 * ℓψ₁ / (1 - γ) ^ 2 * ‖θ₁ - θ₂‖) / (1 - γ) := fun sa ↦ by
      dsimp only [Q₁, Q₁₂]
      rw [← ProbabilityTheory.randPolicyQValue_sub P r₁ r₂ hγ₀ hγ₁ _ sa.1 sa.2]
      exact ProbabilityTheory.abs_randPolicyQValue_le P (r₁ - r₂) hγ₀ hγ₁ _ (fun s a ↦
        (abs_curry_le_norm (eucGrad f (lam θ₁) - eucGrad f (lam θ₂)) s a).trans
          ((hf_lip _ (hmem θ₁) _ (hmem θ₂)).trans (mul_le_mul_of_nonneg_left hlam_l1 hℓf₂)))
        sa.1 sa.2
    exact (norm_sum_mul_smul_le (lam θ₂) _ _ hlam_w hQ12 (fun sa ↦ hpart1.1 θ₁ sa.1 sa.2)
      (by positivity) (by positivity)).trans_eq (by field_simp [h1γ.ne']; ring)
  have hT₃ : ‖∑ sa : S × A, T₃ sa‖ ≤ 4 * ℓψ₁ ^ 2 * ℓf₁ / (1 - γ) ^ 3 * ‖θ₁ - θ₂‖ := by
    have hπ := fun s ↦ sum_abs_softmaxPolicy_sub_le ψ s θ₁ θ₂ (fun θ a' ↦ hdiff_ψ θ s a')
      (fun θ a' ↦ hψ₁ θ s a')
    have h0 := (norm_sum_mul_smul_le (lam θ₂) (fun sa ↦ Q₁₂ sa - Q₂ sa) _ hlam_w
      (fun sa ↦ abs_randPolicyQValue_sub_policy_le P r₂ hγ₀ hγ₁ hℓf₁ (hr_bd θ₂) _ _ hπ sa.1 sa.2)
      (fun sa ↦ hpart1.1 θ₁ sa.1 sa.2) (by positivity) (by positivity)).trans_eq
      (by field_simp [h1γ.ne']; ring : (1 - γ)⁻¹ * ((γ * ℓf₁ * (2 * ℓψ₁ * ‖θ₁ - θ₂‖) /
        (1 - γ) ^ 2) * (2 * ℓψ₁)) = 4 * γ * ℓψ₁ ^ 2 * ℓf₁ / (1 - γ) ^ 3 * ‖θ₁ - θ₂‖)
    exact h0.trans (mul_le_mul_of_nonneg_right (by gcongr; linarith) (norm_nonneg _))
  have hT₄ : ‖∑ sa : S × A, T₄ sa‖ ≤ 2 * ℓf₁ * (ℓψ₂ + ℓψ₁ ^ 2) / (1 - γ) ^ 2 * ‖θ₁ - θ₂‖ :=
    (norm_sum_mul_smul_le (lam θ₂) _ _ hlam_w
      (fun sa ↦ ProbabilityTheory.abs_randPolicyQValue_le P _ hγ₀ hγ₁ _ (hr_bd θ₂) sa.1 sa.2)
      (fun sa ↦ hpart1.2.2.1 θ₁ θ₂ sa.1 sa.2) (div_nonneg hℓf₁ h1γ.le) (by positivity)).trans_eq
      (by field_simp [h1γ.ne'])
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_add_le _ _))))).trans
      ((add_le_add hT₁ (add_le_add hT₂ (add_le_add hT₃ hT₄))).trans_eq (by ring))

/-- **Proposition F.2, Part III**: gradient Lipschitz smoothness
of $\theta \mapsto f(\lambda^{\pi_\theta})$ with respect to $\theta \in E$ with explicit constant
$4\ell_{f,2}\ell_{\psi,1}^2/(1-\gamma)^4 + 8\ell_{\psi,1}^2\ell_{f,1}/(1-\gamma)^3 +
2\ell_{f,1}(\ell_{\psi,2} + \ell_{\psi,1}^2)/(1-\gamma)^2$. -/
theorem prop_F_theta_smooth_part3 {S : Type*} [Fintype S]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ψ : E → S → A → ℝ) {ℓψ₁ ℓψ₂ : ℝ} (hℓψ₁ : 0 ≤ ℓψ₁) (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff_ψ : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ ψ θ' s a) θ)
    (hgrad_diff : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a) θ') θ)
    (hψ₁ : ∀ θ s a, ‖gradient (fun θ' ↦ ψ θ' s a) θ‖ ≤ ℓψ₁)
    (hψ₂ : ∀ θ s a, ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ ψ θ'' s a) θ') θ‖ ≤ ℓψ₂)
    (f : (S × A → ℝ) → ℝ) {ℓf₁ ℓf₂ : ℝ} (hℓf₁ : 0 ≤ ℓf₁) (hℓf₂ : 0 ≤ ℓf₂)
    (hf_diff : ∀ lam ∈ localOccupancySubsimplex S A γ, DifferentiableAt ℝ f lam)
    (hf_bd : ∀ lam ∈ localOccupancySubsimplex S A γ, ‖eucGrad f lam‖ ≤ ℓf₁)
    (hf_lip : ∀ lam₁ ∈ localOccupancySubsimplex S A γ, ∀ lam₂ ∈ localOccupancySubsimplex S A γ,
      ‖eucGrad f lam₁ - eucGrad f lam₂‖ ≤ ℓf₂ * localOccL2Norm (lam₁ - lam₂))
    (θ₁ θ₂ : E) :
    ‖gradient (fun θ' ↦ f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s' ↦ (ρ s').toReal) (softmaxPolicy ψ θ'))) θ₁ -
      gradient (fun θ' ↦ f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
        (fun s' ↦ (ρ s').toReal) (softmaxPolicy ψ θ'))) θ₂‖ ≤
      (4 * ℓf₂ * ℓψ₁ ^ 2 / (1 - γ) ^ 4 + 8 * ℓψ₁ ^ 2 * ℓf₁ / (1 - γ) ^ 3 +
        2 * ℓf₁ * (ℓψ₂ + ℓψ₁ ^ 2) / (1 - γ) ^ 2) * ‖θ₁ - θ₂‖ :=
  prop_F_theta_smooth_part3_l1 P ρ hγ₀ hγ₁ ψ hℓψ₁ hℓψ₂ hdiff_ψ hgrad_diff hψ₁ hψ₂ f hℓf₁ hℓf₂
    hf_diff hf_bd
    (fun lam₁ h₁ lam₂ h₂ ↦ (hf_lip lam₁ h₁ lam₂ h₂).trans
      (mul_le_mul_of_nonneg_left (localOccL2Norm_le_sum_abs _) hℓf₂))
    θ₁ θ₂

end SoftmaxCalculus

end GeneralSoftmaxParameterization

section MultiAgentSoftmax

variable {n : ℕ} {Θ S A : Fin n → Type*}

private def localParamProjCLM (Θ : Fin n → Type*) [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, NormedSpace ℝ (Θ i)] (i : Fin n) : GlobalParam Θ →L[ℝ] Θ i :=
  LinearMap.mkContinuous ⟨⟨fun x ↦ x i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1
    fun x ↦ (one_mul ‖x‖).symm ▸ PiLp.norm_apply_le x i

private def localParamSingleCLM (Θ : Fin n → Type*) [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, NormedSpace ℝ (Θ i)] (i : Fin n) : Θ i →L[ℝ] GlobalParam Θ :=
  LinearMap.mkContinuous
    ⟨⟨paramSingle i, fun u v ↦ by
        ext j; by_cases h : j = i
        · subst h; change paramSingle j (u + v) j = paramSingle j u j + paramSingle j v j
          simp [paramSingle_self]
        · simp [paramSingle_of_ne h]⟩,
      fun c u ↦ by
        ext j; by_cases h : j = i
        · subst h; change paramSingle j (c • u) j = c • paramSingle j u j
          simp [paramSingle_self]
        · simp [paramSingle_of_ne h]⟩ 1
    fun v ↦ by
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg v), PiLp.norm_eq_of_L2]
      refine le_of_eq (congr_arg Real.sqrt ?_)
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
          change ‖paramSingle i v j‖ ^ 2 = 0; rw [paramSingle_of_ne hj, norm_zero, sq, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      change ‖paramSingle i v i‖ ^ 2 = ‖v‖ ^ 2; rw [paramSingle_self]

private theorem sum_localParamSingleCLM_apply [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, NormedSpace ℝ (Θ i)] (f : ∀ i : Fin n, Θ i) (j : Fin n) :
    (∑ i : Fin n, localParamSingleCLM Θ i (f i)).ofLp j = f j := by
  change (∑ i : Fin n, paramSingle i (f i)).ofLp j = f j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j
    (fun i _ hij ↦ paramSingle_of_ne hij.symm _) (fun hj ↦ absurd (Finset.mem_univ j) hj),
    paramSingle_self]

private theorem gradient_sum_local [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ) {ℓψ₁ : ℝ} (hℓψ₁ : 0 ≤ ℓψ₁)
    (hdiff_ψ : ∀ i θi s ai, DifferentiableAt ℝ (fun θi' ↦ ψ i θi' s ai) θi)
    (hψ₁ : ∀ i θi s ai, ‖gradient (fun θi' ↦ ψ i θi' s ai) θi‖ ≤ ℓψ₁)
    (θ : GlobalParam Θ) (s : GlobalState S) (a : GlobalAction A) :
    HasGradientAt (fun θ' : GlobalParam Θ ↦ ∑ i : Fin n, ψ i (θ' i) s (a i))
      (WithLp.toLp 2 fun i ↦ gradient (fun θi' ↦ ψ i θi' s (a i)) (θ i)) θ ∧
    ‖gradient (fun θ' : GlobalParam Θ ↦ ∑ i : Fin n, ψ i (θ' i) s (a i)) θ‖ ≤
      Real.sqrt n * ℓψ₁ := by
  have hgrad : HasGradientAt (fun θ' : GlobalParam Θ ↦ ∑ i : Fin n, ψ i (θ' i) s (a i))
      (WithLp.toLp 2 fun i ↦ gradient (fun θi' ↦ ψ i θi' s (a i)) (θ i)) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      (hdiff_ψ i (θ i) s (a i)).hasGradientAt.hasFDerivAt.comp θ
        (localParamProjCLM Θ i).hasFDerivAt
    have hD : (InnerProductSpace.toDual ℝ (GlobalParam Θ))
          (WithLp.toLp 2 fun i ↦ gradient (fun θi' ↦ ψ i θi' s (a i)) (θ i)) =
        ∑ i : Fin n, (InnerProductSpace.toDual ℝ (Θ i))
          (gradient (fun θi' ↦ ψ i θi' s (a i)) (θ i)) ∘SL localParamProjCLM Θ i := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.comp_apply]; rfl
    exact hD ▸ hsum
  refine ⟨hgrad, ?_⟩
  rw [hgrad.gradient]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg n) hℓψ₁) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_le_sum fun i _ ↦ sq_le_sq'
    (by linarith [norm_nonneg (gradient (fun θi' ↦ ψ i θi' s (a i)) (θ i))])
    (hψ₁ i (θ i) s (a i))).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)])

private theorem fderiv_gradient_sum_local [∀ i, NormedAddCommGroup (Θ i)]
    [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ) {ℓψ₁ ℓψ₂ : ℝ} (hℓψ₁ : 0 ≤ ℓψ₁)
    (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff_ψ : ∀ i θi s ai, DifferentiableAt ℝ (fun θi' ↦ ψ i θi' s ai) θi)
    (hgrad_diff : ∀ i θi s ai,
      DifferentiableAt ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi)
    (hψ₁ : ∀ i θi s ai, ‖gradient (fun θi' ↦ ψ i θi' s ai) θi‖ ≤ ℓψ₁)
    (hψ₂ : ∀ i θi s ai,
      ‖fderiv ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi‖ ≤ ℓψ₂)
    (θ : GlobalParam Θ) (s : GlobalState S) (a : GlobalAction A) :
    DifferentiableAt ℝ
        (fun θ' ↦ gradient (fun θ'' : GlobalParam Θ ↦ ∑ i : Fin n, ψ i (θ'' i) s (a i)) θ') θ ∧
      ‖fderiv ℝ
        (fun θ' ↦ gradient (fun θ'' : GlobalParam Θ ↦ ∑ i : Fin n, ψ i (θ'' i) s (a i)) θ')
        θ‖ ≤ ℓψ₂ := by
  classical
  let g_loc : ∀ i : Fin n, Θ i → Θ i := fun i θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s (a i)) θi'
  let H : ∀ i : Fin n, Θ i →L[ℝ] Θ i := fun i ↦ fderiv ℝ (g_loc i) (θ i)
  let L : GlobalParam Θ →L[ℝ] GlobalParam Θ :=
    ∑ i : Fin n, (localParamSingleCLM Θ i).comp ((H i).comp (localParamProjCLM Θ i))
  have hL : HasFDerivAt
      (fun θ' ↦ gradient (fun θ'' : GlobalParam Θ ↦ ∑ i : Fin n, ψ i (θ'' i) s (a i)) θ')
      L θ := by
    rw [show (fun θ' : GlobalParam Θ ↦
          gradient (fun θ'' : GlobalParam Θ ↦ ∑ i : Fin n, ψ i (θ'' i) s (a i)) θ') =
        fun θ' ↦ ∑ i : Fin n, localParamSingleCLM Θ i
          (g_loc i (localParamProjCLM Θ i θ')) from by
      ext θ' j
      rw [(gradient_sum_local ψ hℓψ₁ hdiff_ψ hψ₁ θ' s a).1.gradient, sum_localParamSingleCLM_apply]
      rfl]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (localParamSingleCLM Θ i).hasFDerivAt.comp θ (by
        change HasFDerivAt (g_loc i ∘ localParamProjCLM Θ i) (H i ∘SL localParamProjCLM Θ i) θ
        exact (hgrad_diff i (θ i) s (a i)).hasFDerivAt.comp θ (localParamProjCLM Θ i).hasFDerivAt)
  refine ⟨hL.differentiableAt, hL.fderiv ▸ ContinuousLinearMap.opNorm_le_bound L hℓψ₂ fun v ↦
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hℓψ₂ (norm_nonneg v)) ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show (L v).ofLp j = H j (v j) by
    dsimp only [L]; rw [FunLike.coe_sum, Finset.sum_apply]; exact sum_localParamSingleCLM_apply _ j]
  exact (sq_le_sq' (by linarith [norm_nonneg (H j (v j)), mul_nonneg hℓψ₂ (norm_nonneg (v j))])
    ((ContinuousLinearMap.le_opNorm (H j) (v j)).trans (mul_le_mul_of_nonneg_right
      (hψ₂ j (θ j) s (a j)) (norm_nonneg _)))).trans_eq (mul_pow _ _ 2)

section FactorizedSoftmaxDef

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Multi-agent factorized softmax policy assigning each agent `i : Fin n` its local
`softmaxPolicy` with score potential `ψ i`. -/
def factorizedSoftmaxPolicy (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ) :
    ParamFactorizedPolicy Θ S A :=
  fun i θi s ↦ softmaxPolicy (fun θi' s' ai ↦ ψ i θi' s' ai) θi s

/-- Definitional unfolding of `factorizedSoftmaxPolicy`. -/
theorem factorizedSoftmaxPolicy_def (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ) :
    factorizedSoftmaxPolicy ψ =
      fun i θi s ↦ softmaxPolicy (fun θi' s' ai ↦ ψ i θi' s' ai) θi s := (rfl)

/-- Coordinate evaluation of `factorizedSoftmaxPolicy`. -/
@[simp]
theorem factorizedSoftmaxPolicy_apply (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ)
    (i : Fin n) (θi : Θ i) (s : GlobalState S) :
    factorizedSoftmaxPolicy ψ i θi s = softmaxPolicy (fun θi' s' ai ↦ ψ i θi' s' ai) θi s :=
  (rfl)

/-- Real-valued local action probability of `factorizedSoftmaxPolicy`. -/
theorem factorizedSoftmaxPolicy_toReal (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ)
    (i : Fin n) (θi : Θ i) (s : GlobalState S) (ai : A i) :
    (factorizedSoftmaxPolicy ψ i θi s ai).toReal =
      Real.exp (ψ i θi s ai) / ∑ ai' : A i, Real.exp (ψ i θi s ai') :=
  softmaxPolicy_toReal _ θi s ai

/-- Strict positivity of every local action probability under `factorizedSoftmaxPolicy`. -/
theorem factorizedSoftmaxPolicy_toReal_pos (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ)
    (i : Fin n) (θi : Θ i) (s : GlobalState S) (ai : A i) :
    0 < (factorizedSoftmaxPolicy ψ i θi s ai).toReal :=
  softmaxPolicy_toReal_pos _ θi s ai

private theorem globalPolicy_evalParamPolicy_factorizedSoftmaxPolicy
    (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ) (θ : GlobalParam Θ) :
    globalPolicy (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ) =
      softmaxPolicy (fun θ' s a ↦ ∑ i : Fin n, ψ i (θ' i) s (a i)) θ := by
  ext s a
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    globalPolicy_apply, ENNReal.toReal_prod, softmaxPolicy_toReal]
  simp only [evalParamPolicy_apply, factorizedSoftmaxPolicy_toReal, Finset.prod_div_distrib,
    Real.exp_sum]
  congr 1; exact Fintype.prod_sum fun i ai ↦ Real.exp (ψ i (θ i) s ai)

end FactorizedSoftmaxDef

variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

private theorem eucGrad_comp_marginalizeOccupancy (i : Fin n) (u : (S i × A i → ℝ) → ℝ)
    (lam : GlobalState S × GlobalAction A → ℝ)
    (hu : DifferentiableAt ℝ u (marginalizeOccupancy i lam)) :
    DifferentiableAt ℝ (fun lam' ↦ u (marginalizeOccupancy i lam')) lam ∧
      ∀ sa : GlobalState S × GlobalAction A,
        eucGrad (fun lam' ↦ u (marginalizeOccupancy i lam')) lam sa =
          eucGrad u (marginalizeOccupancy i lam) (sa.1 i, sa.2 i) := by
  classical
  let M : (GlobalState S × GlobalAction A → ℝ) →L[ℝ] (S i × A i → ℝ) :=
    (marginalizeOccupancyLinearMap i).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun lam' ↦ u (marginalizeOccupancy i lam'))
      ((fderiv ℝ u (marginalizeOccupancy i lam)).comp M) lam := by
    rw [← marginalizeOccupancyLinearMap_apply i lam] at hu ⊢
    exact (hu.hasFDerivAt.comp lam M.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun lam' ↦
        congrArg u (marginalizeOccupancyLinearMap_apply i lam').symm)
  refine ⟨hcomp.differentiableAt, fun sa ↦ ?_⟩
  rw [eucGrad_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, eucGrad_apply]
  congr 1; ext p
  change (marginalizeOccupancyLinearMap i) (Pi.single sa (1 : ℝ)) p =
    (Pi.single (sa.1 i, sa.2 i) (1 : ℝ) : S i × A i → ℝ) p
  rw [marginalizeOccupancyLinearMap_apply, marginalizeOccupancy_apply_eq_sum,
    Finset.sum_eq_single sa (fun sa' _ hsa ↦ by simp [Pi.single_eq_of_ne hsa]) (by simp),
    Pi.single_eq_same]
  by_cases hp : sa.1 i = p.1 ∧ sa.2 i = p.2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h,
      show p = (sa.1 i, sa.2 i) from Prod.ext hp.1.symm hp.2.symm, Pi.single_eq_same]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Pi.single_eq_of_ne fun h ↦
      hp ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩]

variable [∀ i, Nonempty (A i)]

private theorem smooth_marginal_utility_softmax
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)] [∀ i, CompleteSpace (Θ i)]
    (mdp : MultiAgentCMDP n S A) (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ)
    {L_lam M_r ℓψ₁ ℓψ₂ : ℝ} (hL_lam : 0 ≤ L_lam) (hMr_pos : 0 ≤ M_r)
    (hℓψ₁ : 0 ≤ ℓψ₁) (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff_ψ : ∀ i θi s ai, DifferentiableAt ℝ (fun θi' ↦ ψ i θi' s ai) θi)
    (hgrad_diff : ∀ i θi s ai,
      DifferentiableAt ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi)
    (hψ₁ : ∀ i θi s ai, ‖gradient (fun θi' ↦ ψ i θi' s ai) θi‖ ≤ ℓψ₁)
    (hψ₂ : ∀ i θi s ai,
      ‖fderiv ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi‖ ≤ ℓψ₂)
    (i : Fin n) (u : (S i × A i → ℝ) → ℝ)
    (hu_diff : ∀ lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
      DifferentiableAt ℝ u lam)
    (hu_bd : ∀ lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
      localOccL2Norm (eucGrad u lam) ≤ M_r)
    (hu_lip : ∀ lam₁ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
      ∀ lam₂ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
        ‖eucGrad u lam₁ - eucGrad u lam₂‖ ≤ L_lam * localOccL2Norm (lam₁ - lam₂)) :
    (∀ θ : GlobalParam Θ, DifferentiableAt ℝ
        (fun θ' ↦ u (fun p ↦ localOccupancy mdp
          (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ') i p.1 p.2)) θ) ∧
      ∀ θ₁ θ₂ : GlobalParam Θ,
        ‖gradient (fun θ' ↦ u (fun p ↦ localOccupancy mdp
            (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ') i p.1 p.2)) θ₁ -
          gradient (fun θ' ↦ u (fun p ↦ localOccupancy mdp
            (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ') i p.1 p.2)) θ₂‖ ≤
          (4 * L_lam * (max 1 (n : ℝ) * ℓψ₁ ^ 2) / (1 - mdp.discount) ^ 4 +
            8 * (max 1 (n : ℝ) * ℓψ₁ ^ 2) * M_r / (1 - mdp.discount) ^ 3 +
            2 * M_r * (ℓψ₂ + max 1 (n : ℝ) * ℓψ₁ ^ 2) / (1 - mdp.discount) ^ 2) * ‖θ₁ - θ₂‖ := by
  let Ψ : GlobalParam Θ → GlobalState S → GlobalAction A → ℝ :=
    fun θ s a ↦ ∑ j : Fin n, ψ j (θ j) s (a j)
  let Fu : (GlobalState S × GlobalAction A → ℝ) → ℝ := fun lam ↦ u (marginalizeOccupancy i lam)
  have hsub : ∀ lam ∈ localOccupancySubsimplex (GlobalState S) (GlobalAction A) mdp.discount,
      marginalizeOccupancy i lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount :=
    fun lam hlam ↦ let ⟨hnn, hsum⟩ := mem_localOccupancySubsimplex_iff.mp hlam
      mem_localOccupancySubsimplex_iff.mpr
        ⟨marginalizeOccupancy_nonneg hnn i, (sum_marginalizeOccupancy i lam).symm ▸ hsum⟩
  have hFu_bd : ∀ lam ∈ localOccupancySubsimplex (GlobalState S) (GlobalAction A) mdp.discount,
      ‖eucGrad Fu lam‖ ≤ M_r := fun lam hlam ↦ by
    rw [pi_norm_le_iff_of_nonneg hMr_pos]; intro sa
    rw [(eucGrad_comp_marginalizeOccupancy i u lam (hu_diff _ (hsub lam hlam))).2 sa,
      Real.norm_eq_abs]
    exact (abs_apply_le_localOccL2Norm _ _).trans (hu_bd _ (hsub lam hlam))
  have hFu_lip : ∀ lam₁ ∈ localOccupancySubsimplex (GlobalState S) (GlobalAction A) mdp.discount,
      ∀ lam₂ ∈ localOccupancySubsimplex (GlobalState S) (GlobalAction A) mdp.discount,
        ‖eucGrad Fu lam₁ - eucGrad Fu lam₂‖ ≤
          L_lam * ∑ sa : GlobalState S × GlobalAction A, |lam₁ sa - lam₂ sa| :=
    fun lam₁ h₁ lam₂ h₂ ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro sa
      rw [Pi.sub_apply, Real.norm_eq_abs,
        (eucGrad_comp_marginalizeOccupancy i u lam₁ (hu_diff _ (hsub lam₁ h₁))).2 sa,
        (eucGrad_comp_marginalizeOccupancy i u lam₂ (hu_diff _ (hsub lam₂ h₂))).2 sa]
      exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm
        (eucGrad u (marginalizeOccupancy i lam₁) - eucGrad u (marginalizeOccupancy i lam₂))
        (sa.1 i, sa.2 i))).trans ((hu_lip _ (hsub lam₁ h₁) _ (hsub lam₂ h₂)).trans
        (mul_le_mul_of_nonneg_left ((localOccL2Norm_le_sum_abs _).trans
          (sum_abs_marginalizeOccupancy_sub_le i lam₁ lam₂)) hL_lam))
  rw [show (fun θ' ↦ u (fun p ↦ localOccupancy mdp
        (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ') i p.1 p.2)) =
      fun θ' ↦ Fu (ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
        mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal) (softmaxPolicy Ψ θ')) from by
    ext θ'; dsimp only [Fu]; congr 1; ext p
    rw [localOccupancy_eq_marginalizeOccupancy, globalOccupancy_def,
      globalPolicy_evalParamPolicy_factorizedSoftmaxPolicy]]
  have hΨ₁ : ∀ θ s a, ‖gradient (fun θ' ↦ Ψ θ' s a) θ‖ ≤ Real.sqrt n * ℓψ₁ :=
    fun θ s a ↦ (gradient_sum_local ψ hℓψ₁ hdiff_ψ hψ₁ θ s a).2
  have hΨ₂ : ∀ θ s a, ‖fderiv ℝ (fun θ' ↦ gradient (fun θ'' ↦ Ψ θ'' s a) θ') θ‖ ≤ ℓψ₂ :=
    fun θ s a ↦ (fderiv_gradient_sum_local ψ hℓψ₁ hℓψ₂ hdiff_ψ hgrad_diff hψ₁ hψ₂ θ s a).2
  have hΨ_diff : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ Ψ θ' s a) θ := fun θ s a ↦
    (gradient_sum_local ψ hℓψ₁ hdiff_ψ hψ₁ θ s a).1.differentiableAt
  have hΨ_grad : ∀ θ s a, DifferentiableAt ℝ (fun θ' ↦ gradient (fun θ'' ↦ Ψ θ'' s a) θ') θ :=
    fun θ s a ↦ (fderiv_gradient_sum_local ψ hℓψ₁ hℓψ₂ hdiff_ψ hgrad_diff hψ₁ hψ₂ θ s a).1
  have hp1 := prop_F_theta_smooth_part1 mdp.globalTransition mdp.initDist mdp.discount_nonneg
    mdp.discount_lt_one Ψ (mul_nonneg (Real.sqrt_nonneg n) hℓψ₁) hℓψ₂ hΨ_diff hΨ_grad hΨ₁ hΨ₂
    Fu hMr_pos (fun lam h ↦ (eucGrad_comp_marginalizeOccupancy i u lam (hu_diff _ (hsub lam h))).1)
    hFu_bd
  have hp3 := prop_F_theta_smooth_part3_l1 mdp.globalTransition mdp.initDist mdp.discount_nonneg
    mdp.discount_lt_one Ψ (mul_nonneg (Real.sqrt_nonneg n) hℓψ₁) hℓψ₂ hΨ_diff hΨ_grad hΨ₁ hΨ₂
    Fu hMr_pos hL_lam (fun lam h ↦ (eucGrad_comp_marginalizeOccupancy i u lam
      (hu_diff _ (hsub lam h))).1) hFu_bd hFu_lip
  have hsqn : (Real.sqrt n * ℓψ₁) ^ 2 ≤ max 1 (n : ℝ) * ℓψ₁ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  refine ⟨fun θ ↦ (hp1.2.2.2 θ).1, fun θ₁ θ₂ ↦ (hp3 θ₁ θ₂).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))⟩

/-- Explicit `HasBoundedScoreAndSmoothUtilities` verification for `factorizedSoftmaxPolicy` given
an explicit uniform shadow-reward bound `M_r`. -/
theorem softmax_hasBoundedScoreAndSmoothUtilities_of_shadowBound
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ) {L_lam M_r ℓψ₁ ℓψ₂ : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam) (hMr_pos : 0 < M_r)
    (hMr : ∀ (i : Fin n) (lam : S i × A i → ℝ),
      lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount →
        localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_r ∧
          localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_r)
    (hℓψ₁ : 0 < ℓψ₁) (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff_ψ : ∀ i θi s ai, DifferentiableAt ℝ (fun θi' ↦ ψ i θi' s ai) θi)
    (hgrad_diff : ∀ i θi s ai,
      DifferentiableAt ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi)
    (hψ₁ : ∀ i θi s ai, ‖gradient (fun θi' ↦ ψ i θi' s ai) θi‖ ≤ ℓψ₁)
    (hψ₂ : ∀ i θi s ai,
      ‖fderiv ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi‖ ≤ ℓψ₂) :
    HasBoundedScoreAndSmoothUtilities mdp prob (factorizedSoftmaxPolicy ψ) Set.univ (2 * ℓψ₁)
      (4 * L_lam * (max 1 (n : ℝ) * ℓψ₁ ^ 2) / (1 - mdp.discount) ^ 4 +
        8 * (max 1 (n : ℝ) * ℓψ₁ ^ 2) * M_r / (1 - mdp.discount) ^ 3 +
        2 * M_r * (ℓψ₂ + max 1 (n : ℝ) * ℓψ₁ ^ 2) / (1 - mdp.discount) ^ 2) := by
  let L_θ : ℝ := 4 * L_lam * (max 1 (n : ℝ) * ℓψ₁ ^ 2) / (1 - mdp.discount) ^ 4 +
    8 * (max 1 (n : ℝ) * ℓψ₁ ^ 2) * M_r / (1 - mdp.discount) ^ 3 +
    2 * M_r * (ℓψ₂ + max 1 (n : ℝ) * ℓψ₁ ^ 2) / (1 - mdp.discount) ^ 2
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hmax : (0 : ℝ) < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hL_lam, hutil_i⟩ := (hasUtilityLipschitzGrad_iff mdp prob L_lam).mp hutil
  have hL_θ_pos : 0 < L_θ := by dsimp only [L_θ]; positivity
  have hf_sm := fun i ↦ smooth_marginal_utility_softmax mdp ψ hL_lam.le hMr_pos.le hℓψ₁.le hℓψ₂
    hdiff_ψ hgrad_diff hψ₁ hψ₂ i (prob.f i) (fun l h ↦ ((hutil_i i).1 l h).1)
    (fun l h ↦ (hMr i l h).1) (fun l₁ h₁ l₂ h₂ ↦ ((hutil_i i).2 l₁ h₁ l₂ h₂).1)
  have hg_sm := fun i ↦ smooth_marginal_utility_softmax mdp ψ hL_lam.le hMr_pos.le hℓψ₁.le hℓψ₂
    hdiff_ψ hgrad_diff hψ₁ hψ₂ i (prob.g i) (fun l h ↦ ((hutil_i i).1 l h).2)
    (fun l h ↦ (hMr i l h).2) (fun l₁ h₁ l₂ h₂ ↦ ((hutil_i i).2 l₁ h₁ l₂ h₂).2)
  have hobj_eq : (fun θ' ↦ prob.globalObjective mdp
        (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ')) =
      fun θ' ↦ (1 / (n : ℝ)) * ∑ i : Fin n, prob.f i (fun p ↦ localOccupancy mdp
        (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ') i p.1 p.2) :=
    funext fun θ' ↦ SafeMARLProblem.globalObjective_def mdp prob _
  rw [hasBoundedScoreAndSmoothUtilities_iff]
  refine ⟨by linarith, hL_θ_pos, fun θ _ ↦ ⟨fun i s ai ↦ ?_, ?_, fun i ↦ ?_⟩,
    fun θ _ θ' _ ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · refine ⟨factorizedSoftmaxPolicy_toReal_pos ψ i (θ i) s ai,
      differentiableAt_softmaxPolicy_toReal _ (θ i) s ai (fun ai' ↦ hdiff_ψ i (θ i) s ai'), ?_⟩
    rw [localScore_def]; simp_rw [factorizedSoftmaxPolicy_apply]
    exact norm_gradient_log_softmaxPolicy_le _ (θ i) s ai (fun ai' ↦ hdiff_ψ i (θ i) s ai')
      (fun ai' ↦ hψ₁ i (θ i) s ai')
  · rw [hobj_eq]; exact (DifferentiableAt.fun_sum fun i _ ↦ (hf_sm i).1 θ).const_mul _
  · simpa only [SafeMARLProblem.constraintValue_def] using (hg_sm i).1 θ
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [show (fun θ'' ↦ prob.globalObjective mdp
          (evalParamPolicy (factorizedSoftmaxPolicy ψ) θ'')) =
          Function.const (GlobalParam Θ) (0 : ℝ) from by
        ext θ''; simp [SafeMARLProblem.globalObjective_def]]
      simp only [gradient_const, sub_self, norm_zero]
      exact mul_nonneg hL_θ_pos.le (norm_nonneg _)
    · have hgrad_obj : ∀ θ'',
          gradient (fun θa ↦ prob.globalObjective mdp
            (evalParamPolicy (factorizedSoftmaxPolicy ψ) θa)) θ'' =
          (1 / (n : ℝ)) • ∑ i : Fin n, gradient (fun θa ↦ prob.f i (fun p ↦ localOccupancy mdp
            (evalParamPolicy (factorizedSoftmaxPolicy ψ) θa) i p.1 p.2)) θ'' := fun θ'' ↦
        HasGradientAt.gradient (by
          rw [hasGradientAt_iff_hasFDerivAt, hobj_eq, map_smul, map_sum]
          exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
            ((hf_sm i).1 θ'').hasGradientAt.hasFDerivAt).const_mul (1 / (n : ℝ)))
      rw [hgrad_obj θ, hgrad_obj θ', ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hf_sm i).2 θ θ'))
        (by positivity)).trans_eq (by simp [Nat.cast_ne_zero.mpr hn_pos.ne'])
  · simpa only [SafeMARLProblem.constraintValue_def] using (hg_sm i).2 θ θ'

/-- Under `HasUtilityLipschitzGrad` and bounded first/second derivatives of local softmax
potentials $\psi_i$, the multi-agent `factorizedSoftmaxPolicy` satisfies
`HasBoundedScoreAndSmoothUtilities` globally on `Set.univ`. -/
theorem softmax_hasBoundedScoreAndSmoothUtilities
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (ψ : ∀ i : Fin n, Θ i → GlobalState S → A i → ℝ) {L_lam ℓψ₁ ℓψ₂ : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam) (hℓψ₁ : 0 < ℓψ₁) (hℓψ₂ : 0 ≤ ℓψ₂)
    (hdiff_ψ : ∀ i θi s ai, DifferentiableAt ℝ (fun θi' ↦ ψ i θi' s ai) θi)
    (hgrad_diff : ∀ i θi s ai,
      DifferentiableAt ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi)
    (hψ₁ : ∀ i θi s ai, ‖gradient (fun θi' ↦ ψ i θi' s ai) θi‖ ≤ ℓψ₁)
    (hψ₂ : ∀ i θi s ai,
      ‖fderiv ℝ (fun θi' ↦ gradient (fun θi'' ↦ ψ i θi'' s ai) θi') θi‖ ≤ ℓψ₂) :
    ∃ L_θ : ℝ, HasBoundedScoreAndSmoothUtilities mdp prob (factorizedSoftmaxPolicy ψ)
      Set.univ (2 * ℓψ₁) L_θ := by
  obtain ⟨M_r, hMr_pos, hMr⟩ := lemma_properties_shadowReward_bound mdp prob hutil
  exact ⟨_, softmax_hasBoundedScoreAndSmoothUtilities_of_shadowBound mdp prob ψ hutil hMr_pos hMr
    hℓψ₁ hℓψ₂ hdiff_ψ hgrad_diff hψ₁ hψ₂⟩

end MultiAgentSoftmax

attribute [nolint defsWithUnderscore] factorizedSoftmaxPolicy softmaxPolicy

end Papers.arxiv_2305_17568
