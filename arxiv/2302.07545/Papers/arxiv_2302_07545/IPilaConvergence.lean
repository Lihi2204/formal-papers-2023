/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07545.CompositeContinuity
public import Papers.arxiv_2302_07545.IPila
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Inertial Proximal Inexact Line-Search Algorithm (`iPila`) and Global KL Convergence

Formalizes `iPila`, abstract descent scheme verification, global Kurdyka–Łojasiewicz convergence,
and a 2D non-vacuity benchmark from Bonettini, Ochs, Prato, and Rebegoldi, Comput. Optim. Appl.
**84** (2023), 319--361 (`arXiv:2302.07545v1`), under standard Lean axioms.

## Source correspondence (`arXiv:2302.07545v1`)
- `Section_applications_COAP.tex:403–466`: `IsIPilaTrajectory`,
  `iPilaCanonicalTrajectory`, `isIPilaTrajectory_iPilaCanonicalTrajectory`.
- `Section_convergence_COAP.tex:576–663` (–, `\eqref{tutto0}`,
  `\eqref{rhok_xs}`): `iPilaDecreaseSeq`, `iPilaRhoSeq`, `iPilaSandwichRemSeq`,
  `iPilaLiteralSandwichRemSeq`, `iPilaSlopeBoundConst`, `iPila_checkH1`, `iPila_checkH2`,
  `iPila_checkH3`, `zeroTruncNonpos`, `exists_counterexample_checkH3_zero_trunc`,
  `exists_counterexample_checkH2_literal_neg`.
- `Section_applications_COAP.tex:476–480` &
  `Section_convergence_COAP.tex:666–671`: `iPila_isAbstractDescentScheme`, `iPila_convergence`,
  `iPila_convergence_of_isKLFunction`, `iPila_convergence_of_hasBoundedSublevels`,
  `exists_nontrivial_iPila_convergence_2D`.

## Formalization Notes
1. `Section_abstract.tex:16` (, `arXiv:2302.07545v1`) writes $d_j = 0$ for $j \le 0$
   instead of $j < 0$, which at $k = 0$ in  (`Section_convergence_COAP.tex:630`)
   gives $0$ on the right (`exists_counterexample_checkH3_zero_trunc`); `zeroExtendNeg` fixes it.
2. `Section_convergence_COAP.tex:622` (, `arXiv:2302.07545v1`) writes
   $(\bar{d} - \tfrac{1}{2})\|x^{(k)} - s^{(k)}\|^2$ in $r_k$, which can be strictly negative when
   $\bar{d} < \tfrac{1}{2}$ (`exists_counterexample_checkH2_literal_neg`); dropping $-\tfrac{1}{2}$
   and using $\bar{d}\|x^{(k)} - s^{(k)}\|^2$ ensures $r_k \ge 0$.
-/
@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient

section Trajectory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Trajectory of the inertial proximal inexact line-search algorithm (`iPila`) with Armijo
backtracking and hybrid trial-point acceptance. -/
structure IsIPilaTrajectory (f₀ : H → ℝ) (f₁ : H → EReal)
    (σ δ_ls α_min α_max β_max γ_min γ_max τ : ℝ)
    (x s y_tilde : ℕ → H) (α β γ lam : ℕ → ℝ) : Prop where
  (σ_mem : σ ∈ Ioo (0 : ℝ) 1) (δ_mem : δ_ls ∈ Ioo (0 : ℝ) 1)
  (α_min_pos : 0 < α_min) (α_min_le_max : α_min ≤ α_max) (β_max_pos : 0 < β_max)
  (γ_min_pos : 0 < γ_min) (γ_min_le_max : γ_min ≤ γ_max) (τ_nonneg : 0 ≤ τ)
  (x0_mem : x 0 ∈ effectiveDomain f₁)
  (α_mem : ∀ k, α k ∈ Icc α_min α_max) (β_mem : ∀ k, β k ∈ Icc 0 β_max)
  inexact_step : ∀ k, IsInexactInertialProx f₀ f₁ (α k) (β k) τ (x k) (s k) (y_tilde k)
  γ_mem : ∀ k, γ k ∈ Icc γ_min γ_max
  lam_eq : ∀ k, lam k = armijoBacktrackStep f₀ f₁ σ δ_ls
    (iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k)) (x k) (s k)
    (iPilaDirX (x k) (y_tilde k)) (iPilaDirS (α k) (β k) (γ k) (x k) (s k) (y_tilde k))
  step_update : ∀ k,
    if iPilaMerit f₀ f₁ (WithLp.toLp 2 (y_tilde k, x k)) ≤
        iPilaMerit f₀ f₁ (WithLp.toLp 2 (x k, s k)) +
          ((σ * lam k * iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k) : ℝ) : EReal)
    then x (k + 1) = y_tilde k ∧ s (k + 1) = x k
    else x (k + 1) = x k + lam k • iPilaDirX (x k) (y_tilde k) ∧
      s (k + 1) = s k + lam k • iPilaDirS (α k) (β k) (γ k) (x k) (s k) (y_tilde k)

section TrajectoryProperties
variable {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {L : ℝ}
  {σ δ_ls α_min α_max β_max γ_min γ_max τ : ℝ} {x s y_tilde : ℕ → H} {α β γ lam : ℕ → ℝ}
/-- Every steplength `lam k` along an `IsIPilaTrajectory` lies in `Ioc (0 : ℝ) 1`. -/
theorem IsIPilaTrajectory.lam_mem_Ioc
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (k : ℕ) : lam k ∈ Ioc (0 : ℝ) 1 := by
  rw [htraj.lam_eq k]; exact armijoBacktrackStep_mem_Ioc f₀ f₁ σ _ (x k) (s k) _ _ htraj.δ_mem
/-- Every primal iterate `x k` along an `IsIPilaTrajectory` remains in `effectiveDomain f₁`. -/
theorem IsIPilaTrajectory.x_mem_effectiveDomain (hf₁ : IsProperClosedConvex f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      x s y_tilde α β γ lam) : ∀ k, x k ∈ effectiveDomain f₁
  | 0 => htraj.x0_mem
  | k + 1 => by
    have ih := htraj.x_mem_effectiveDomain hf₁ k
    have hstep := htraj.step_update k; split_ifs at hstep with hcond
    · exact hstep.1 ▸ (htraj.inexact_step k).1
    · rw [hstep.1, iPilaDirX_def]; have hlam := htraj.lam_mem_Ioc k
      have hcomb : x k + lam k • (y_tilde k - x k) = (1 - lam k) • x k + lam k • y_tilde k := by
        rw [sub_smul, one_smul, smul_sub]; abel
      exact hcomb ▸ hf₁.convex_effectiveDomain ih (htraj.inexact_step k).1
        (sub_nonneg.2 hlam.2) hlam.1.le (sub_add_cancel 1 _)
/-- **Armijo merit decrease**:
$\Phi(x^{(k+1)}, s^{(k+1)}) \le \Phi(x^{(k)}, s^{(k)}) + \sigma \lambda_k \Delta_k$. -/
theorem IsIPilaTrajectory.iPilaMerit_succ_le_armijo (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (k : ℕ) : iPilaMerit f₀ f₁ (WithLp.toLp 2 (x (k + 1), s (k + 1))) ≤
      iPilaMerit f₀ f₁ (WithLp.toLp 2 (x k, s k)) + ((σ * lam k *
        iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k) : ℝ) : EReal) := by
  have hstep := htraj.step_update k; split_ifs at hstep with hcond
  · rwa [hstep.1, hstep.2]
  · rw [hstep.1, hstep.2, htraj.lam_eq k]
    exact isArmijoStep_armijoBacktrackStep hf₁ hsm hlip htraj.σ_mem htraj.δ_mem htraj.α_min_pos
      (htraj.α_mem k).1 (htraj.α_mem k).2 (htraj.β_mem k).1 (htraj.β_mem k).2
      (htraj.γ_min_pos.le.trans (htraj.γ_mem k).1) (htraj.γ_mem k).2 htraj.τ_nonneg
      (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)
/-- **Trial-point merit dominance**: `Φ(x_{k+1}, s_{k+1}) ≤ Φ(y_tilde_k, x_k)`. -/
theorem IsIPilaTrajectory.iPilaMerit_succ_le_trial (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (k : ℕ) : iPilaMerit f₀ f₁ (WithLp.toLp 2 (x (k + 1), s (k + 1))) ≤
      iPilaMerit f₀ f₁ (WithLp.toLp 2 (y_tilde k, x k)) := by
  have hstep := htraj.step_update k; split_ifs at hstep with hcond
  · rw [hstep.1, hstep.2]
  · exact (htraj.iPilaMerit_succ_le_armijo hf₁ hsm hlip k).trans (lt_of_not_ge hcond).le
/-- Uniform positive lower bound `iPilaLambdaMin ≤ lam k` along any `IsIPilaTrajectory`. -/
theorem IsIPilaTrajectory.iPilaLambdaMin_le_lam (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (k : ℕ) : iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ ≤ lam k := by
  rw [htraj.lam_eq k]
  exact (iPilaLambdaMin_le_armijoBacktrackStep hf₁ hsm hlip htraj.σ_mem htraj.δ_mem
    htraj.α_min_pos (htraj.α_mem k).1 (htraj.α_mem k).2 (htraj.β_mem k).1 (htraj.β_mem k).2
    (htraj.γ_min_pos.le.trans (htraj.γ_mem k).1) (htraj.γ_mem k).2 htraj.τ_nonneg
    (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)).1
/-- Primal step-length bound `‖x (k + 1) - x k‖ ≤ ‖y_tilde k - x k‖`. -/
theorem IsIPilaTrajectory.norm_x_succ_sub_le
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (k : ℕ) : ‖x (k + 1) - x k‖ ≤ ‖y_tilde k - x k‖ := by
  have hstep := htraj.step_update k; split_ifs at hstep with hcond
  · rw [hstep.1]
  · rw [hstep.1, add_sub_cancel_left, iPilaDirX_def, norm_smul]; have hlam := htraj.lam_mem_Ioc k
    rw [Real.norm_of_nonneg hlam.1.le]
    exact (mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)).trans_eq (one_mul _)
end TrajectoryProperties

/-- Canonical `iPila` trajectory `(x, s, y_tilde, lam)` from `(x₀, s₀)` and `(α, β, γ)`. -/
noncomputable irreducible_def iPilaCanonicalTrajectory (f₀ : H → ℝ) (f₁ : H → EReal) (σ δ_ls : ℝ)
    (x₀ s₀ : H) (α β γ : ℕ → ℝ) : (ℕ → H) × (ℕ → H) × (ℕ → H) × (ℕ → ℝ) :=
  let step : ℕ → H × H → H × H := fun n p ↦
    let yk := exactInertialProx f₀ f₁ (α n) (β n) p.1 p.2
    let Δk := iPilaDelta f₀ f₁ (α n) (β n) (γ n) p.1 p.2 yk
    let dx := iPilaDirX p.1 yk; let ds := iPilaDirS (α n) (β n) (γ n) p.1 p.2 yk
    let lk := armijoBacktrackStep f₀ f₁ σ δ_ls Δk p.1 p.2 dx ds
    @ite _ (iPilaMerit f₀ f₁ (WithLp.toLp 2 (yk, p.1)) ≤
        iPilaMerit f₀ f₁ (WithLp.toLp 2 (p.1, p.2)) + ((σ * lk * Δk : ℝ) : EReal))
      (Classical.propDecidable _) (yk, p.1) (p.1 + lk • dx, p.2 + lk • ds)
  let xs : ℕ → H × H := fun k ↦ Nat.rec (x₀, s₀) step k
  let x := fun k ↦ (xs k).1; let s := fun k ↦ (xs k).2
  let y := fun k ↦ exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k)
  let lam := fun k ↦ armijoBacktrackStep f₀ f₁ σ δ_ls
    (iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y k)) (x k) (s k)
    (iPilaDirX (x k) (y k)) (iPilaDirS (α k) (β k) (γ k) (x k) (s k) (y k))
  (x, s, y, lam)
/-- Unconditional existence of an `IsIPilaTrajectory` for any valid parameters and `(x₀, s₀)`. -/
theorem isIPilaTrajectory_iPilaCanonicalTrajectory (f₀ : H → ℝ) (f₁ : H → EReal)
    (σ δ_ls α_min α_max β_max γ_min γ_max τ : ℝ) (x₀ s₀ : H) (α β γ : ℕ → ℝ)
    (hf₁ : IsProperClosedConvex f₁) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hδ : δ_ls ∈ Ioo (0 : ℝ) 1)
    (hα_min : 0 < α_min) (hα_le : α_min ≤ α_max) (hβ_max : 0 < β_max)
    (hγ_min : 0 < γ_min) (hγ_le : γ_min ≤ γ_max) (hτ : 0 ≤ τ)
    (hx₀ : x₀ ∈ effectiveDomain f₁) (hα : ∀ k, α k ∈ Icc α_min α_max)
    (hβ : ∀ k, β k ∈ Icc 0 β_max) (hγ : ∀ k, γ k ∈ Icc γ_min γ_max) :
    let T := iPilaCanonicalTrajectory f₀ f₁ σ δ_ls x₀ s₀ α β γ
    T.1 0 = x₀ ∧ T.2.1 0 = s₀ ∧ IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      T.1 T.2.1 T.2.2.1 α β γ T.2.2.2 := by
  dsimp only; rw [iPilaCanonicalTrajectory_def]; dsimp only
  set step : ℕ → H × H → H × H := fun n p ↦
    let yk := exactInertialProx f₀ f₁ (α n) (β n) p.1 p.2
    let Δk := iPilaDelta f₀ f₁ (α n) (β n) (γ n) p.1 p.2 yk
    let dx := iPilaDirX p.1 yk; let ds := iPilaDirS (α n) (β n) (γ n) p.1 p.2 yk
    let lk := armijoBacktrackStep f₀ f₁ σ δ_ls Δk p.1 p.2 dx ds
    @ite _ (iPilaMerit f₀ f₁ (WithLp.toLp 2 (yk, p.1)) ≤
        iPilaMerit f₀ f₁ (WithLp.toLp 2 (p.1, p.2)) + ((σ * lk * Δk : ℝ) : EReal))
      (Classical.propDecidable _) (yk, p.1) (p.1 + lk • dx, p.2 + lk • ds)
  let xs : ℕ → H × H := fun k ↦ Nat.rec (x₀, s₀) step k
  let x := fun k ↦ (xs k).1; let s := fun k ↦ (xs k).2
  let y := fun k ↦ exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k)
  let lam := fun k ↦ armijoBacktrackStep f₀ f₁ σ δ_ls
    (iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y k)) (x k) (s k)
    (iPilaDirX (x k) (y k)) (iPilaDirS (α k) (β k) (γ k) (x k) (s k) (y k))
  have hstep : ∀ k, if iPilaMerit f₀ f₁ (WithLp.toLp 2 (y k, x k)) ≤
        iPilaMerit f₀ f₁ (WithLp.toLp 2 (x k, s k)) +
          ((σ * lam k * iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y k) : ℝ) : EReal)
      then x (k + 1) = y k ∧ s (k + 1) = x k
      else x (k + 1) = x k + lam k • iPilaDirX (x k) (y k) ∧
        s (k + 1) = s k + lam k • iPilaDirS (α k) (β k) (γ k) (x k) (s k) (y k) := fun k ↦ by
    have hpair : xs (k + 1) = step k (xs k) := rfl; dsimp only [step] at hpair
    split_ifs at hpair ⊢ with hcond <;> exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hy_dom : ∀ k, y k ∈ effectiveDomain f₁ := fun k ↦ exactInertialProx_mem_effectiveDomain
    f₀ (β k) hf₁ (lt_of_lt_of_le hα_min (hα k).1) (x k) (s k)
  have hx_dom : ∀ k, x k ∈ effectiveDomain f₁ := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      have hk := hstep k; split_ifs at hk with hcond
      · exact hk.1 ▸ hy_dom k
      · rw [hk.1, iPilaDirX_def]
        have hlk : lam k ∈ Ioc (0 : ℝ) 1 :=
          armijoBacktrackStep_mem_Ioc f₀ f₁ σ _ (x k) (s k) _ _ hδ
        have hcomb : x k + lam k • (y k - x k) = (1 - lam k) • x k + lam k • y k := by
          rw [sub_smul, one_smul, smul_sub]; abel
        exact hcomb ▸ hf₁.convex_effectiveDomain ih (hy_dom k)
          (sub_nonneg.2 hlk.2) hlk.1.le (sub_add_cancel 1 _)
  exact ⟨rfl, rfl, ⟨hσ, hδ, hα_min, hα_le, hβ_max, hγ_min, hγ_le, hτ, hx₀, hα, hβ,
    fun k ↦ isInexactInertialProx_exactInertialProx hf₁ (lt_of_lt_of_le hα_min (hα k).1) hτ
      (s k) (hx_dom k), hγ, fun _ ↦ rfl, hstep⟩⟩
end Trajectory

section AbstractConditions
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma tendsto_zero_of_sq {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hsq : Tendsto (fun k ↦ u k ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) :=
  ((by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq :
    Tendsto (fun k ↦ Real.sqrt (u k ^ 2)) atTop (𝓝 0))).congr fun k ↦ Real.sqrt_sq (hu k)
/-- Decrease sequence $d_k = \sqrt{-\Delta_k}$ for `iPila`. -/
noncomputable def iPilaDecreaseSeq (f₀ : H → ℝ) (f₁ : H → EReal)
    (x s y_tilde : ℕ → H) (α β γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (-iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k))
/-- Auxiliary merit parameter $\rho^{(k)}$ for `iPila`. -/
noncomputable def iPilaRhoSeq (f₀ : H → ℝ) (f₁ : H → EReal) (L α_min α_max β_max τ : ℝ)
    (x s y_tilde : ℕ → H) (α β : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * (-(crucialConstC L α_min α_max β_max τ + α_max / inexactTheta τ) *
    (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal +
    crucialConstD α_min β_max * ‖x k - s k‖ ^ 2))
/-- Nonnegative sandwich remainder sequence $r_k \ge 0$ for `iPila`. -/
noncomputable def iPilaSandwichRemSeq (f₀ : H → ℝ) (f₁ : H → EReal) (L α_min α_max β_max τ : ℝ)
    (x s y_tilde : ℕ → H) (α β : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 / 2 * (iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β k) ^ 2 -
    crucialConstBarC L α_max β_max τ *
      (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal +
    crucialConstBarD α_min β_max * ‖x k - s k‖ ^ 2
/-- Literal remainder sequence $r_k^{\mathrm{lit}} = \tfrac{1}{2}(\rho^{(k)})^2 - \bar{c}\,
h^{(k)}(\tilde{y}^{(k)}; x^{(k)}, s^{(k)}) + (\bar{d} - \tfrac{1}{2})\|x^{(k)} - s^{(k)}\|^2$. -/
noncomputable def iPilaLiteralSandwichRemSeq (f₀ : H → ℝ) (f₁ : H → EReal)
    (L α_min α_max β_max τ : ℝ) (x s y_tilde : ℕ → H) (α β : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 / 2 * (iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β k) ^ 2 -
    crucialConstBarC L α_max β_max τ *
      (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal +
    (crucialConstBarD α_min β_max - 1 / 2) * ‖x k - s k‖ ^ 2
/-- Positive relative-error constant $b = A + B$ for `iPila`. -/
noncomputable def iPilaSlopeBoundConst (L α_min α_max β_max γ_min τ : ℝ) : ℝ :=
  subgradBoundQ L α_min α_max β_max τ * (1 + 1 / Real.sqrt γ_min) +
    Real.sqrt (2 * max (crucialConstC L α_min α_max β_max τ + α_max / inexactTheta τ)
      (crucialConstD α_min β_max / γ_min))

section VerifyConditions
variable {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {L : ℝ}
  {σ δ_ls α_min α_max β_max γ_min γ_max τ : ℝ} {x s y_tilde : ℕ → H} {α β γ lam : ℕ → ℝ}
/-- Nonnegativity of `iPilaDecreaseSeq`. -/
theorem iPilaDecreaseSeq_nonneg (f₀ : H → ℝ) (f₁ : H → EReal)
    (x s y_tilde : ℕ → H) (α β γ : ℕ → ℝ) (k : ℕ) :
    0 ≤ iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ k := Real.sqrt_nonneg _
/-- Squared identity `iPilaDecreaseSeq ... k ^ 2 = -iPilaDelta ...` along `IsIPilaTrajectory`. -/
theorem sq_iPilaDecreaseSeq (hf₁ : IsProperClosedConvex f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (k : ℕ) : iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ k ^ 2 =
      -iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k) :=
  Real.sq_sqrt (neg_nonneg.2 (iPilaDelta_nonpos hf₁
    (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1)
    (htraj.γ_min_pos.le.trans (htraj.γ_mem k).1) htraj.τ_nonneg
    (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)))
/-- **Sufficient decrease condition** for `iPila` with `d_k = √(-Δ_k)` and `a_k = σ λ_min`. -/
theorem iPila_sufficientDecreaseCond (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      x s y_tilde α β γ lam) :
    SufficientDecreaseCond (iPilaMerit f₀ f₁) x s (iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ)
      (fun _ ↦ σ * iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ) := by
  set lam_min := iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ
  have hlam_pos : 0 < lam_min := iPilaLambdaMin_pos hlip.1 htraj.σ_mem htraj.δ_mem htraj.α_min_pos
    htraj.β_max_pos.le (htraj.γ_min_pos.le.trans htraj.γ_min_le_max)
  refine ⟨fun _ ↦ mul_pos htraj.σ_mem.1 hlam_pos, fun k ↦ ?_⟩
  set Δk := iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k)
  have hΔ_np : Δk ≤ 0 := iPilaDelta_nonpos hf₁ (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1)
    (htraj.γ_min_pos.le.trans (htraj.γ_mem k).1) htraj.τ_nonneg
    (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)
  have hlam_le := mul_le_mul_of_nonneg_left (htraj.iPilaLambdaMin_le_lam hf₁ hsm hlip k)
    htraj.σ_mem.1.le
  have harm := (htraj.iPilaMerit_succ_le_armijo hf₁ hsm hlip k).trans
    (add_le_add_right (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonpos_right hlam_le hΔ_np)) _)
  let z1 := WithLp.toLp 2 (x (k + 1), s (k + 1)); let z0 := WithLp.toLp 2 (x k, s k)
  rw [← EReal.coe_toReal (iPilaMerit_ne_top_iff.2 (htraj.x_mem_effectiveDomain hf₁ (k + 1)))
      (iPilaMerit_ne_bot f₀ hf₁.ne_bot z1),
    ← EReal.coe_toReal (iPilaMerit_ne_top_iff.2 (htraj.x_mem_effectiveDomain hf₁ k))
      (iPilaMerit_ne_bot f₀ hf₁.ne_bot z0), ← EReal.coe_add, EReal.coe_le_coe_iff] at harm ⊢
  rw [sq_iPilaDecreaseSeq hf₁ htraj k]; dsimp only [Δk, lam_min] at harm ⊢; linarith
/-- **Sufficient decrease and asymptotic vanishing of step and subproblem residuals**. -/
theorem iPila_checkH1 (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      x s y_tilde α β γ lam) :
    SufficientDecreaseCond (iPilaMerit f₀ f₁) x s (iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ)
        (fun _ ↦ σ * iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ) ∧
      Summable (fun k ↦ -iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k)) ∧
      Tendsto (fun k ↦ ‖x k - s k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖y_tilde k - x k‖) atTop (𝓝 0) := by
  have hdesc := iPila_sufficientDecreaseCond hf₁ hsm hlip htraj
  set a₀ := σ * iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ
  set nΔ := fun k ↦ -iPilaDelta f₀ f₁ (α k) (β k) (γ k) (x k) (s k) (y_tilde k)
  obtain ⟨M, hM⟩ := exists_lowerBound_iPilaMerit hbdd
  let φ_val : ℕ → ℝ := fun k ↦ (iPilaMerit f₀ f₁ (WithLp.toLp 2 (x k, s k))).toReal
  have hφ_coe : ∀ k, (φ_val k : EReal) = iPilaMerit f₀ f₁ (WithLp.toLp 2 (x k, s k)) := fun k ↦
    EReal.coe_toReal (iPilaMerit_ne_top_iff.2 (htraj.x_mem_effectiveDomain hf₁ k))
      (iPilaMerit_ne_bot f₀ hf₁.ne_bot _)
  have hφ_ge : ∀ k, M ≤ φ_val k := fun k ↦
    EReal.coe_le_coe_iff.1 ((hM _).trans_eq (hφ_coe k).symm)
  have hstep_r : ∀ k, a₀ * nΔ k ≤ φ_val k - φ_val (k + 1) := fun k ↦ by
    have h := hdesc.2 k
    rw [← hφ_coe (k + 1), ← hφ_coe k, sq_iPilaDecreaseSeq hf₁ htraj k, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
    dsimp only [a₀, nΔ]; linarith
  have htel : ∀ N, ∑ k ∈ Finset.range N, (φ_val k - φ_val (k + 1)) = φ_val 0 - φ_val N :=
    fun N ↦ by induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hΔ_nn : ∀ k, 0 ≤ nΔ k := fun k ↦
    neg_nonneg.2 (iPilaDelta_nonpos hf₁ (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1)
      (htraj.γ_min_pos.le.trans (htraj.γ_mem k).1) htraj.τ_nonneg
      (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k))
  have hsum : Summable nΔ := by
    refine summable_of_sum_range_le hΔ_nn (c := (φ_val 0 - M) / a₀) fun N ↦ ?_
    rw [le_div_iff₀' (hdesc.1 0), Finset.mul_sum]
    linarith [Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hstep_r k, htel N, hφ_ge N]
  have hΔ_lim := hsum.tendsto_atTop_zero
  have hh_np : ∀ k, (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal ≤ 0 :=
    fun k ↦ toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁
      (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1) htraj.τ_nonneg
      (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)
  have ha_pos : 0 < inexactTheta τ / (2 * α_max) :=
    div_pos (inexactTheta_pos htraj.τ_nonneg) (by linarith [htraj.α_min_pos, htraj.α_min_le_max])
  have hΔ_bd := fun k ↦ iPilaDelta_le_neg_norm_sq hf₁
    (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1) (htraj.α_mem k).2 (htraj.γ_mem k).1
    htraj.τ_nonneg (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)
  have hxs_sq_le : ∀ k, ‖x k - s k‖ ^ 2 ≤ nΔ k / γ_min := fun k ↦ by
    rw [le_div_iff₀' htraj.γ_min_pos]; dsimp only [nΔ]
    linarith [hΔ_bd k, mul_nonneg ha_pos.le (sq_nonneg ‖y_tilde k - x k‖)]
  have hxs_lim := tendsto_zero_of_sq (fun _ ↦ norm_nonneg _)
    (squeeze_zero (fun _ ↦ sq_nonneg _) hxs_sq_le (by simpa using hΔ_lim.div_const γ_min))
  have hnh_le : ∀ k, -(inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal ≤
      nΔ k := fun k ↦ by
    dsimp only [nΔ]; rw [iPilaDelta_def]
    linarith [mul_nonneg (htraj.γ_min_pos.le.trans (htraj.γ_mem k).1) (sq_nonneg ‖x k - s k‖)]
  have hh_lim : Tendsto (fun k ↦
      (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal) atTop (𝓝 0) := by
    simpa using (squeeze_zero (fun k ↦ neg_nonneg.2 (hh_np k)) hnh_le hΔ_lim).neg
  set c_yx := inexactTheta τ / (2 * α_max)
  have hyx_sq_le : ∀ k, ‖y_tilde k - x k‖ ^ 2 ≤ nΔ k / c_yx := fun k ↦ by
    rw [le_div_iff₀' ha_pos]; dsimp only [nΔ, c_yx]
    linarith [hΔ_bd k, mul_nonneg htraj.γ_min_pos.le (sq_nonneg ‖x k - s k‖)]
  exact ⟨hdesc, hsum, hxs_lim, hh_lim, tendsto_zero_of_sq (fun _ ↦ norm_nonneg _)
    (squeeze_zero (fun _ ↦ sq_nonneg _) hyx_sq_le (by simpa using hΔ_lim.div_const c_yx))⟩
private lemma iPilaRhoSeq_radicand_nonneg (hf₁ : IsProperClosedConvex f₁)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (k : ℕ) : 0 ≤ -(crucialConstC L α_min α_max β_max τ + α_max / inexactTheta τ) *
      (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal +
      crucialConstD α_min β_max * ‖x k - s k‖ ^ 2 := by
  have hα_max_pos : 0 < α_max := lt_of_lt_of_le htraj.α_min_pos htraj.α_min_le_max
  have hh_np := toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁
    (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1) htraj.τ_nonneg
    (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)
  have hc_nn := crucialConstC_nonneg hlip.1.le htraj.α_min_pos hα_max_pos.le
    htraj.β_max_pos.le htraj.τ_nonneg
  linarith [mul_nonneg (add_nonneg hc_nn
      (div_nonneg hα_max_pos.le (inexactTheta_pos htraj.τ_nonneg).le)) (neg_nonneg.2 hh_np),
    mul_nonneg (crucialConstD_nonneg htraj.α_min_pos htraj.β_max_pos.le) (sq_nonneg ‖x k - s k‖)]
/-- **Merit sandwich condition** for `iPila` with `u k = exactInertialProx ...`, together with
`iPilaRhoSeq → 0` and `‖exactInertialProx ... - x k‖ → 0`. -/
theorem iPila_checkH2 (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      x s y_tilde α β γ lam) :
    MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) (iPilaMerit f₀ f₁) x
        (fun k ↦ exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k))
        (iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β) s
        (iPilaSandwichRemSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β) ∧
      Tendsto (iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k) - x k‖) atTop (𝓝 0) := by
  obtain ⟨_, _, hxs_lim, hh_lim, _⟩ := iPila_checkH1 hf₁ hsm hlip hbdd htraj
  set ρ := iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β
  set r := iPilaSandwichRemSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β
  set u := fun k ↦ exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k)
  have hα_max : 0 < α_max := lt_of_lt_of_le htraj.α_min_pos htraj.α_min_le_max
  have hθ_pos := inexactTheta_pos htraj.τ_nonneg
  have hbarc_nn := crucialConstBarC_nonneg hlip.1.le hα_max.le htraj.β_max_pos.le htraj.τ_nonneg
  have hbard_nn := crucialConstBarD_nonneg htraj.α_min_pos htraj.β_max_pos.le
  have hρ_sq : ∀ k, 1 / 2 * (ρ k) ^ 2 =
      -(crucialConstC L α_min α_max β_max τ + α_max / inexactTheta τ) *
        (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal +
        crucialConstD α_min β_max * ‖x k - s k‖ ^ 2 := fun k ↦ by
    dsimp only [ρ, iPilaRhoSeq]
    have hrad := iPilaRhoSeq_radicand_nonneg hf₁ hlip htraj k
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hrad)]; ring
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    dsimp only [r, iPilaSandwichRemSeq]
    have hh_np := toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁
      (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1) htraj.τ_nonneg
      (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)
    have h1 : 0 ≤ 1 / 2 * (ρ k) ^ 2 := by positivity
    linarith [mul_nonneg hbarc_nn (neg_nonneg.2 hh_np),
      mul_nonneg hbard_nn (sq_nonneg ‖x k - s k‖)]
  have hxs_sq_lim : Tendsto (fun k ↦ ‖x k - s k‖ ^ 2) atTop (𝓝 0) := by simpa using hxs_lim.pow 2
  have hρ_sq_lim : Tendsto (fun k ↦ 1 / 2 * (ρ k) ^ 2) atTop (𝓝 0) := by
    simp_rw [hρ_sq]; have hsum_lim := (hh_lim.const_mul
      (-(crucialConstC L α_min α_max β_max τ + α_max / inexactTheta τ))).add
      (hxs_sq_lim.const_mul (crucialConstD α_min β_max))
    rwa [mul_zero, mul_zero, add_zero] at hsum_lim
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := tendsto_zero_of_sq (fun _ ↦ Real.sqrt_nonneg _) (by
    have h2 := hρ_sq_lim.const_mul 2; rw [mul_zero] at h2; exact h2.congr fun k ↦ by ring)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hsum_r := (hρ_sq_lim.sub (hh_lim.const_mul (crucialConstBarC L α_max β_max τ))).add
      (hxs_sq_lim.const_mul (crucialConstBarD α_min β_max))
    rwa [mul_zero, sub_zero, mul_zero, add_zero] at hsum_r
  have hu_diff_lim : Tendsto (fun k ↦ ‖u k - x k‖) atTop (𝓝 0) := by
    have hsq_le : ∀ k, ‖u k - x k‖ ^ 2 ≤ (2 * α_max * (1 + τ / 2)) *
        -(inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal := fun k ↦ by
      have hα_k := lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1
      have hm := mul_le_mul_of_nonneg_left (inexact_dist_exact_sq_le hf₁ hα_k
        (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)) (by positivity : 0 ≤ 2 * α k)
      have hl : 2 * α k * (1 / (2 * α k) * ‖u k - x k‖ ^ 2) = ‖u k - x k‖ ^ 2 := by
        field_simp [hα_k.ne']
      have hnh := neg_nonneg.2 (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα_k
        htraj.τ_nonneg (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k))
      have := (htraj.α_mem k).2; nlinarith [htraj.τ_nonneg]
    have hrhs0 := hh_lim.neg.const_mul (2 * α_max * (1 + τ / 2)); rw [neg_zero, mul_zero] at hrhs0
    exact tendsto_zero_of_sq (fun _ ↦ norm_nonneg _)
      (squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hrhs0)
  have hbot_f := TauCeti.erealCompositeObj_ne_bot (f := f₀) hf₁.ne_bot
  refine ⟨⟨hr_nn, hr_lim, fun k ↦ ?_⟩, hρ_lim, hu_diff_lim⟩
  have hα_k := lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1
  have hx_dom := htraj.x_mem_effectiveDomain hf₁ k; have hy_dom := (htraj.inexact_step k).1
  have hu_dom := exactInertialProx_mem_effectiveDomain f₀ (β k) hf₁ hα_k (x k) (s k)
  have htop_x : TauCeti.erealCompositeObj f₀ f₁ (x k) ≠ ⊤ :=
    mt TauCeti.erealCompositeObj_eq_top_iff.1 hx_dom
  have htop_y : TauCeti.erealCompositeObj f₀ f₁ (y_tilde k) ≠ ⊤ :=
    mt TauCeti.erealCompositeObj_eq_top_iff.1 hy_dom
  have htop_u : TauCeti.erealCompositeObj f₀ f₁ (u k) ≠ ⊤ :=
    mt TauCeti.erealCompositeObj_eq_top_iff.1 hu_dom
  refine ⟨(htraj.iPilaMerit_succ_le_trial hf₁ hsm hlip k).trans ?_, ?_⟩
  · have hge := toReal_erealCompositeObj_exactInertialProx_ge hf₁ hsm hlip htraj.α_min_pos
      (htraj.α_mem k).1 (htraj.α_mem k).2 (htraj.β_mem k).1 (htraj.β_mem k).2 htraj.τ_nonneg
      hx_dom (htraj.inexact_step k)
    have hm := mul_le_mul_of_nonneg_left (inexact_dist_approx_sq_le hf₁ hα_k htraj.τ_nonneg hx_dom
      (htraj.inexact_step k)) (by positivity : 0 ≤ α k / inexactTheta τ)
    have hl : α k / inexactTheta τ * (inexactTheta τ / (2 * α k) * ‖y_tilde k - x k‖ ^ 2) =
        1 / 2 * ‖y_tilde k - x k‖ ^ 2 := by field_simp [hα_k.ne', hθ_pos.ne']
    have hnh := neg_nonneg.2 (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα_k
      htraj.τ_nonneg hx_dom (htraj.inexact_step k))
    have hhalf_yx : 1 / 2 * ‖y_tilde k - x k‖ ^ 2 ≤ (α_max / inexactTheta τ) *
        -(inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal := by
      linarith [mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (htraj.α_mem k).2 hθ_pos.le) hnh]
    rw [iPilaMerit_apply, meritF_apply, ← EReal.coe_toReal htop_y (hbot_f _),
      ← EReal.coe_toReal htop_u (hbot_f _), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hρ_sq k]
    dsimp only [u] at *; linarith
  · have hle := toReal_erealCompositeObj_exactInertialProx_le hf₁ hsm hlip htraj.α_min_pos
      (htraj.α_mem k).1 (htraj.α_mem k).2 (htraj.β_mem k).1 (htraj.β_mem k).2 htraj.τ_nonneg
      hx_dom (htraj.inexact_step k)
    rw [meritF_apply, iPilaMerit_apply, ← EReal.coe_toReal htop_u (hbot_f _),
      ← EReal.coe_toReal htop_x (hbot_f _), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    dsimp only [u, r, iPilaSandwichRemSeq, ρ] at *; linarith [sq_nonneg ‖x k - s k‖]
/-- **Relative error condition** for `iPila` with `I = {1}`, `θ 1 = 1`, `ζ k = 0`, `bSeq k = 1`,
and explicit positive constant `iPilaSlopeBoundConst`. -/
theorem iPila_checkH3 (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      x s y_tilde α β γ lam) :
    RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁))
      (fun k ↦ exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k))
      (iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β)
      (iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ) (fun _ ↦ 1) := by
  set b := iPilaSlopeBoundConst L α_min α_max β_max γ_min τ
  have hq_pos : 0 < subgradBoundQ L α_min α_max β_max τ :=
    subgradBoundQ_pos hlip.1 htraj.α_min_pos
  have hγ_rt_pos : 0 < Real.sqrt γ_min := Real.sqrt_pos.2 htraj.γ_min_pos
  have hb_pos : 0 < b := add_pos_of_pos_of_nonneg (mul_pos hq_pos (by positivity))
    (Real.sqrt_nonneg _)
  refine ⟨b, hb_pos, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, {1}, Finset.singleton_nonempty 1,
    fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, fun _ ↦ one_pos, fun k ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul, Finset.sum_singleton, one_mul, add_sub_cancel_right,
    zeroExtendNeg_natCast, add_zero]
  have hα_k := lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1
  have hx_dom := htraj.x_mem_effectiveDomain hf₁ k
  set y_hat := exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k)
  set ρk := iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β k
  set dk := iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ k
  set nh := -(inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal
  have hnh_nn : 0 ≤ nh := neg_nonneg.2 (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx
    hf₁ hα_k htraj.τ_nonneg hx_dom (htraj.inexact_step k))
  have hρk_nn : 0 ≤ ρk := Real.sqrt_nonneg _
  have hdk_nn : 0 ≤ dk := iPilaDecreaseSeq_nonneg f₀ f₁ x s y_tilde α β γ k
  have hsl_le := lazySlope_meritF_le_of_mem (z := WithLp.toLp 2 (y_hat, ρk))
    (toDual_exactInertialSubgrad_mem_limitingSubdiff (f₀ := f₀) (α := α k) (β := β k)
      hf₁ hsm hα_k (x k) (s k))
  rw [LinearIsometryEquiv.norm_map, WithLp.toLp_snd] at hsl_le
  change lazySlope (meritF (TauCeti.erealCompositeObj f₀ f₁)) (WithLp.toLp 2 (y_hat, ρk)) ≤
    ENNReal.ofReal (‖exactInertialSubgrad f₀ f₁ (α k) (β k) (x k) (s k)‖ + |ρk|) at hsl_le
  rw [abs_of_nonneg hρk_nn] at hsl_le
  have hnh_add_γ : nh + γ_min * ‖x k - s k‖ ^ 2 ≤ dk ^ 2 := by
    rw [sq_iPilaDecreaseSeq hf₁ htraj k, iPilaDelta_def]; dsimp only [nh]
    linarith [mul_le_mul_of_nonneg_right (htraj.γ_mem k).1 (sq_nonneg ‖x k - s k‖)]
  have hrt_nh : Real.sqrt nh ≤ dk := (Real.sqrt_le_sqrt
    (by linarith [mul_nonneg htraj.γ_min_pos.le (sq_nonneg ‖x k - s k‖)])).trans_eq
    (Real.sqrt_sq hdk_nn)
  have hrt_xs : ‖x k - s k‖ ≤ (1 / Real.sqrt γ_min) * dk := by
    have h1 : Real.sqrt γ_min * ‖x k - s k‖ ≤ dk := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul htraj.γ_min_pos.le,
        ← Real.sqrt_sq hdk_nn]
      exact Real.sqrt_le_sqrt (by linarith)
    exact ((le_div_iff₀' hγ_rt_pos).2 h1).trans_eq (by ring)
  have hv_le : ‖exactInertialSubgrad f₀ f₁ (α k) (β k) (x k) (s k)‖ ≤
      subgradBoundQ L α_min α_max β_max τ * (1 + 1 / Real.sqrt γ_min) * dk :=
    (norm_exactInertialSubgrad_le_sqrt_add hf₁ hlip htraj.α_min_pos (htraj.α_mem k).1
      (htraj.α_mem k).2 (htraj.β_mem k).1 (htraj.β_mem k).2 htraj.τ_nonneg hx_dom
      (htraj.inexact_step k)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hrt_nh hrt_xs) hq_pos.le).trans_eq (by ring))
  set M_ρ := max (crucialConstC L α_min α_max β_max τ + α_max / inexactTheta τ)
    (crucialConstD α_min β_max / γ_min)
  have hM_nn : 0 ≤ M_ρ := (div_nonneg (crucialConstD_nonneg htraj.α_min_pos htraj.β_max_pos.le)
    htraj.γ_min_pos.le).trans (le_max_right _ _)
  have hρ_le : ρk ≤ Real.sqrt (2 * M_ρ) * dk := by
    have hm1 := mul_le_mul_of_nonneg_right (le_max_left _ _ : _ ≤ M_ρ) hnh_nn
    have hc2 : crucialConstD α_min β_max ≤ M_ρ * γ_min :=
      (div_le_iff₀ htraj.γ_min_pos).1 (le_max_right _ _)
    have hm2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖x k - s k‖)
    have hm3 := mul_le_mul_of_nonneg_left hnh_add_γ hM_nn
    have hrad : 2 * (-(crucialConstC L α_min α_max β_max τ + α_max / inexactTheta τ) *
        (inertialSubproblem f₀ f₁ (α k) (β k) (x k) (s k) (y_tilde k)).toReal +
        crucialConstD α_min β_max * ‖x k - s k‖ ^ 2) ≤ (2 * M_ρ) * dk ^ 2 := by
      dsimp only [nh] at hm1 hm3; linarith
    dsimp only [ρk, iPilaRhoSeq]
    exact (Real.sqrt_le_sqrt hrad).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hdk_nn])
  exact hsl_le.trans (ENNReal.ofReal_le_ofReal
    ((add_le_add hv_le hρ_le).trans_eq (by dsimp only [b, iPilaSlopeBoundConst, M_ρ]; ring)))
end VerifyConditions
/-- Alternative integer truncation setting `j ≤ 0` to `0` (as written literally in the informal
prose of the relative-error condition). -/
def zeroTruncNonpos (d : ℕ → ℝ) (j : ℤ) : ℝ := if 0 < j then d j.toNat else 0
/-- **Sharpness counterexample if `j ≤ 0` is truncated to `0`**: on `H = ℝ` with
$f_0(t) = \tfrac{1}{2}t^2$, $f_1 \equiv 0$, and $x^{(0)} = s^{(0)} = 1$, there exists a genuine
`IsIPilaTrajectory` such that at $k = 0$ with $I = \{1\}$, $\theta_1 = 1$, and $\zeta \equiv 0$,
$b_1 \|\partial \mathcal{F}(\hat{y}^{(0)}, \rho^{(0)})\|_- \le b d^{\mathrm{trunc}}_{0 + 1 - 1}$
fails for every $b > 0$, $b_1 > 0$, and $\rho^{(0)} \in \mathbb{R}$. -/
theorem exists_counterexample_checkH3_zero_trunc :
    ∃ (f₀ : ℝ → ℝ) (f₁ : ℝ → EReal) (x s y_tilde : ℕ → ℝ) (α β γ lam : ℕ → ℝ),
      IsProperClosedConvex f₁ ∧ IsSmoothOnDomainClosure f₀ f₁ Set.univ ∧
        HasLipschitzGradOnDomain f₀ f₁ 1 ∧ IsCompositeBoundedBelow f₀ f₁ ∧
        IsIPilaTrajectory f₀ f₁ (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 x s y_tilde α β γ lam ∧
        ∀ (b b₁ ρ₀ : ℝ), 0 < b → 0 < b₁ →
          ¬ (ENNReal.ofReal b₁ *
              lazySlope (meritF (TauCeti.erealCompositeObj f₀ f₁))
                (WithLp.toLp 2 (exactInertialProx f₀ f₁ (α 0) (β 0) (x 0) (s 0), ρ₀)) ≤
            ENNReal.ofReal (b * ∑ i ∈ ({1} : Finset ℤ),
              (1 : ℝ) * zeroTruncNonpos (iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ)
                ((0 : ℤ) + 1 - i) + 0)) := by
  let f₀ : ℝ → ℝ := fun t ↦ 1 / 2 * t ^ 2; let f₁ : ℝ → EReal := fun _ ↦ 0
  have hf₁ : IsProperClosedConvex f₁ :=
    ⟨isProperPotential_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩,
      lowerSemicontinuous_const, fun ⟨_, _⟩ hr₁ ⟨_, _⟩ hr₂ _ _ ha hb _ ↦
        EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hr₁))
          (mul_nonneg hb (EReal.coe_nonneg.1 hr₂)))⟩
  have hsm : IsSmoothOnDomainClosure f₀ f₁ Set.univ :=
    ⟨isOpen_univ, subset_univ _, (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 2)).contDiffOn⟩
  have hgrad : ∀ t : ℝ, gradient f₀ t = t := fun t ↦ by
    have heq : f₀ = fun y : ℝ ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by ext y; simp [f₀, Real.norm_eq_abs]
    rw [heq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have hlip : HasLipschitzGradOnDomain f₀ f₁ 1 :=
    ⟨one_pos, fun t₁ _ t₂ _ ↦ by rw [hgrad, hgrad, one_mul]⟩
  have hbdd : IsCompositeBoundedBelow f₀ f₁ := ⟨0, fun t ↦ by
    rw [TauCeti.erealCompositeObj_def, add_zero, EReal.coe_le_coe_iff]; dsimp [f₀]; positivity⟩
  let α : ℕ → ℝ := fun _ ↦ 1 / 2; let β : ℕ → ℝ := fun _ ↦ 0; let γ : ℕ → ℝ := fun _ ↦ 1
  let T := iPilaCanonicalTrajectory f₀ f₁ (1 / 2) (1 / 2) 1 1 α β γ
  obtain ⟨hx0, hs0, htraj⟩ := isIPilaTrajectory_iPilaCanonicalTrajectory f₀ f₁
    (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 1 1 α β γ hf₁
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) le_rfl
    one_pos one_pos le_rfl le_rfl EReal.zero_ne_top
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hy_hat : exactInertialProx f₀ f₁ (α 0) (β 0) (T.1 0) (T.2.1 0) = 1 / 2 := by
    rw [hx0, hs0]; symm
    rw [eq_exactInertialProx_iff_mem_subdifferential_f₁ hf₁ (by norm_num : (0 : ℝ) < α 0),
      hgrad 1, TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ ?_⟩
    have hzero : -(1 / α 0) • ((1 / 2 : ℝ) - 1 + α 0 • (1 : ℝ) - β 0 • ((1 : ℝ) - 1)) = 0 := by
      dsimp only [α, β]; norm_num
    rw [hzero]; simp [f₁]
  refine ⟨f₀, f₁, T.1, T.2.1, T.2.2.1, α, β, γ, T.2.2.2, hf₁, hsm, hlip, hbdd, htraj,
    fun b b₁ ρ₀ _ hb₁ hle ↦ ?_⟩
  rw [Finset.sum_singleton, add_sub_cancel_right,
    (by rfl : zeroTruncNonpos (iPilaDecreaseSeq f₀ f₁ T.1 T.2.1 T.2.2.1 α β γ) 0 = 0),
    mul_zero, mul_zero, add_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero, mul_eq_zero] at hle
  have hstat := (isStationaryPoint_meritF_iff.1
    (lazySlope_eq_zero_iff.1 (hle.resolve_left (ENNReal.ofReal_pos.2 hb₁).ne'))).1
  rw [WithLp.toLp_fst, hy_hat, isStationaryPoint_erealCompositeObj_iff hf₁ hsm,
    hgrad (1 / 2), TauCeti.mem_subdifferential_iff] at hstat
  have h0 := hstat.2.2 0
  simp only [f₁, zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, zero_sub,
    mul_neg, neg_mul, neg_neg, EReal.coe_nonpos] at h0
  linarith

/-- **Counterexample to nonnegativity of the literal `checkH2` remainder**: on `H = ℝ` with
$f_0(t) = \tfrac{1}{2}t^2$, $f_1 \equiv 0$, $x^{(0)} = 0$, $s^{(0)} = 1$,
$\alpha_{\min} = \alpha_{\max} = \alpha_k = 2$, $\beta_{\max} = \tfrac{1}{4}$, $\beta_k = 0$,
$\gamma_{\min} = \gamma_{\max} = \gamma_k = 1$, and $\tau = 0$, one has $\bar{d} = \tfrac{1}{16}
< \tfrac{1}{2}$ and $r_0^{\mathrm{lit}} = -\tfrac{3}{8} < 0$. -/
theorem exists_counterexample_checkH2_literal_neg :
    ∃ (f₀ : ℝ → ℝ) (f₁ : ℝ → EReal) (x s y_tilde : ℕ → ℝ) (α β γ lam : ℕ → ℝ),
      IsProperClosedConvex f₁ ∧ IsSmoothOnDomainClosure f₀ f₁ Set.univ ∧
        HasLipschitzGradOnDomain f₀ f₁ 1 ∧ IsCompositeBoundedBelow f₀ f₁ ∧
        IsIPilaTrajectory f₀ f₁ (1 / 2) (1 / 2) 2 2 (1 / 4) 1 1 0 x s y_tilde α β γ lam ∧
        iPilaLiteralSandwichRemSeq f₀ f₁ 1 2 2 (1 / 4) 0 x s y_tilde α β 0 < 0 := by
  let f₀ : ℝ → ℝ := fun t ↦ 1 / 2 * t ^ 2; let f₁ : ℝ → EReal := fun _ ↦ 0
  have hf₁ : IsProperClosedConvex f₁ :=
    ⟨isProperPotential_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩,
      lowerSemicontinuous_const, fun ⟨_, _⟩ hr₁ ⟨_, _⟩ hr₂ _ _ ha hb _ ↦
        EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hr₁))
          (mul_nonneg hb (EReal.coe_nonneg.1 hr₂)))⟩
  have hsm : IsSmoothOnDomainClosure f₀ f₁ Set.univ :=
    ⟨isOpen_univ, subset_univ _, (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 2)).contDiffOn⟩
  have hgrad : ∀ t : ℝ, gradient f₀ t = t := fun t ↦ by
    have heq : f₀ = fun y : ℝ ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by ext y; simp [f₀, Real.norm_eq_abs]
    rw [heq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have hlip : HasLipschitzGradOnDomain f₀ f₁ 1 :=
    ⟨one_pos, fun t₁ _ t₂ _ ↦ by rw [hgrad, hgrad, one_mul]⟩
  have hbdd : IsCompositeBoundedBelow f₀ f₁ := ⟨0, fun t ↦ by
    rw [TauCeti.erealCompositeObj_def, add_zero, EReal.coe_le_coe_iff]; dsimp [f₀]; positivity⟩
  let α : ℕ → ℝ := fun _ ↦ 2; let β : ℕ → ℝ := fun _ ↦ 0; let γ : ℕ → ℝ := fun _ ↦ 1
  let T := iPilaCanonicalTrajectory f₀ f₁ (1 / 2) (1 / 2) 0 1 α β γ
  obtain ⟨hx0, hs0, htraj⟩ := isIPilaTrajectory_iPilaCanonicalTrajectory f₀ f₁
    (1 / 2) (1 / 2) 2 2 (1 / 4) 1 1 0 0 1 α β γ hf₁
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) le_rfl
    (by norm_num) one_pos le_rfl le_rfl EReal.zero_ne_top
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, by norm_num⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hy_tilde0 : T.2.2.1 0 = 0 := by
    have heq_y := eq_exactInertialProx_of_tau_zero hf₁ (by norm_num : (0 : ℝ) < α 0)
      (htraj.inexact_step 0)
    rw [heq_y, hx0, hs0]; symm
    rw [eq_exactInertialProx_iff_mem_subdifferential_f₁ hf₁ (by norm_num : (0 : ℝ) < α 0),
      hgrad 0, TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ ?_⟩
    have hzero : -(1 / α 0) • ((0 : ℝ) - 0 + α 0 • (0 : ℝ) - β 0 • ((0 : ℝ) - 1)) = 0 := by
      dsimp only [α, β]; norm_num
    rw [hzero]; simp [f₁]
  have hh0 : (inertialSubproblem f₀ f₁ (α 0) (β 0) (T.1 0) (T.2.1 0) (T.2.2.1 0)).toReal = 0 := by
    rw [hx0, hy_tilde0, inertialSubproblem_self f₀ (α 0) (β 0) (T.2.1 0) EReal.zero_ne_bot
      EReal.zero_ne_top, EReal.toReal_zero]
  have hrho_sq : 1 / 2 * (iPilaRhoSeq f₀ f₁ 1 2 2 (1 / 4) 0 T.1 T.2.1 T.2.2.1 α β 0) ^ 2 =
      1 / 16 := by
    dsimp only [iPilaRhoSeq]
    have hrad : 2 * (-(crucialConstC 1 2 2 (1 / 4) 0 + 2 / inexactTheta 0) *
        (inertialSubproblem f₀ f₁ (α 0) (β 0) (T.1 0) (T.2.1 0) (T.2.2.1 0)).toReal +
        crucialConstD 2 (1 / 4) * ‖T.1 0 - T.2.1 0‖ ^ 2) = 1 / 8 := by
      rw [hh0, hx0, hs0, crucialConstD_def]; norm_num
    rw [hrad, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨f₀, f₁, T.1, T.2.1, T.2.2.1, α, β, γ, T.2.2.2, hf₁, hsm, hlip, hbdd, htraj, ?_⟩
  rw [iPilaLiteralSandwichRemSeq, hrho_sq, hh0, hx0, hs0, crucialConstBarD_def]; norm_num
end AbstractConditions
section Convergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section CompleteConvergence
variable [CompleteSpace H] {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {L : ℝ}
  {σ δ_ls α_min α_max β_max γ_min γ_max τ : ℝ} {x s y_tilde : ℕ → H} {α β γ lam : ℕ → ℝ}
/-- **Step-distance condition** for `iPila` with `p = √(2 α_max / θ(τ))` and lag `k' = 0`. -/
theorem iPila_stepDistanceCond (hf₁ : IsProperClosedConvex f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      x s y_tilde α β γ lam) :
    StepDistanceCond x (iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ) := by
  have hα_max_pos : 0 < α_max := lt_of_lt_of_le htraj.α_min_pos htraj.α_min_le_max
  have hθ_pos := inexactTheta_pos htraj.τ_nonneg
  refine ⟨Real.sqrt (2 * α_max / inexactTheta τ),
    Real.sqrt_pos.2 (div_pos (by positivity) hθ_pos), 0, fun k ↦ ?_⟩
  rw [add_zero, zeroExtendNeg_natCast]
  have hle := iPilaDelta_le_neg_norm_sq hf₁ (lt_of_lt_of_le htraj.α_min_pos (htraj.α_mem k).1)
    (htraj.α_mem k).2 (htraj.γ_mem k).1 htraj.τ_nonneg
    (htraj.x_mem_effectiveDomain hf₁ k) (htraj.inexact_step k)
  have hsq : ‖y_tilde k - x k‖ ^ 2 ≤
      (2 * α_max / inexactTheta τ) * (iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ k) ^ 2 := by
    rw [sq_iPilaDecreaseSeq hf₁ htraj k, div_mul_eq_mul_div, le_div_iff₀ hθ_pos]
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * α_max)
    have hl : 2 * α_max * (inexactTheta τ / (2 * α_max) * ‖y_tilde k - x k‖ ^ 2) =
        inexactTheta τ * ‖y_tilde k - x k‖ ^ 2 := by field_simp [hα_max_pos.ne']
    have := htraj.γ_min_pos
    have hγ_nn : 0 ≤ 2 * α_max * (γ_min * ‖x k - s k‖ ^ 2) := by positivity
    linarith
  exact (htraj.norm_x_succ_sub_le k).trans ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (by
      rw [Real.sqrt_mul (by positivity),
        Real.sqrt_sq (iPilaDecreaseSeq_nonneg _ _ _ _ _ _ _ _ k)])))
/-- **Full abstract descent scheme verification** for `iPila`. -/
theorem iPila_isAbstractDescentScheme (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ
      x s y_tilde α β γ lam) :
    IsAbstractDescentScheme (meritF (TauCeti.erealCompositeObj f₀ f₁)) (iPilaMerit f₀ f₁) x
      (fun k ↦ exactInertialProx f₀ f₁ (α k) (β k) (x k) (s k))
      (iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β) s
      (iPilaDecreaseSeq f₀ f₁ x s y_tilde α β γ) := by
  have hdesc := iPila_sufficientDecreaseCond hf₁ hsm hlip htraj
  obtain ⟨hms, _, hu_diff⟩ := iPila_checkH2 hf₁ hsm hlip hbdd htraj
  have hrel := iPila_checkH3 hf₁ hsm hlip htraj
  have hparam := parameterSeqCond_const (hdesc.1 0) one_pos
  have hb_inf : 0 < sInf (Set.range (fun _ : ℕ ↦ (1 : ℝ))) := by simp [Set.range_const]
  exact ⟨isProperPotential_meritF (isProperPotential_erealCompositeObj f₀ hf₁.isProperPotential),
    lowerSemicontinuous_meritF (lowerSemicontinuous_erealCompositeObj hf₁ hsm),
    isProperPotential_iPilaMerit f₀ hf₁, lowerSemicontinuous_iPilaMerit hf₁ hsm,
    exists_lowerBound_iPilaMerit hbdd, iPilaDecreaseSeq_nonneg f₀ f₁ x s y_tilde α β γ,
    ⟨_, _, _, hdesc, hms, hrel, hparam⟩,
    subseqContinuityCond_meritF_of_tendsto_diff hf₁ hsm (exists_lowerBound_iPilaMerit hbdd)
      (iPilaDecreaseSeq_nonneg f₀ f₁ x s y_tilde α β γ) hdesc hparam.2.2.2.2 hms hrel hb_inf
      hu_diff,
    iPila_stepDistanceCond hf₁ htraj⟩
end CompleteConvergence
section FiniteDimConvergence
variable [FiniteDimensional ℝ H] {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {L : ℝ}
  {σ δ_ls α_min α_max β_max γ_min γ_max τ : ℝ} {x s y_tilde : ℕ → H} {α β γ lam : ℕ → ℝ}
/-- **Global convergence of `iPila` under the Kurdyka–Łojasiewicz property**: if
`meritF (TauCeti.erealCompositeObj f₀ f₁)` is a KL function and `Set.range x` is bounded, then
`∑ ‖x (k + 1) - x k‖ < ∞` and `x k` converges to a stationary point of `f₀ + f₁`. -/
theorem iPila_convergence (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (hkl : IsKLFunction (meritF (TauCeti.erealCompositeObj f₀ f₁)))
    (hx_bdd : Bornology.IsBounded (Set.range x)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ ∃ x_star : H, Tendsto x atTop (𝓝 x_star) ∧
      IsStationaryPoint (TauCeti.erealCompositeObj f₀ f₁) x_star := by
  have hscheme := iPila_isAbstractDescentScheme hf₁ hsm hlip hbdd htraj
  obtain ⟨_, hρ_lim, _⟩ := iPila_checkH2 hf₁ hsm hlip hbdd htraj
  set ρ := iPilaRhoSeq f₀ f₁ L α_min α_max β_max τ x s y_tilde α β
  obtain ⟨Cx, hCx⟩ := Metric.isBounded_iff.1 hx_bdd
  obtain ⟨Cρ, hCρ⟩ := Metric.isBounded_iff.1 (Metric.isBounded_range_of_tendsto ρ hρ_lim)
  have hz_bdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k))) := by
    refine Metric.isBounded_iff.2 ⟨Real.sqrt (max Cx 0 ^ 2 + max Cρ 0 ^ 2), ?_⟩
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩; rw [WithLp.prod_dist_eq_of_L2]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · rw [WithLp.toLp_fst, WithLp.toLp_fst]
      exact sq_le_sq' (by linarith [dist_nonneg (x := x j) (y := x k), le_max_right Cx 0])
        ((hCx (mem_range_self j) (mem_range_self k)).trans (le_max_left Cx 0))
    · rw [WithLp.toLp_snd, WithLp.toLp_snd]
      exact sq_le_sq' (by linarith [dist_nonneg (x := ρ j) (y := ρ k), le_max_right Cρ 0])
        ((hCρ (mem_range_self j) (mem_range_self k)).trans (le_max_left Cρ 0))
  obtain ⟨_, hstep_sum, _, hstat_fn⟩ := abstract_scheme_convergence hscheme hz_bdd hkl
  obtain ⟨x_star, hz_lim, hstat_z⟩ := hstat_fn 0 hρ_lim
  exact ⟨hstep_sum, x_star,
    ((WithLp.continuous_fst 2 H ℝ).tendsto (WithLp.toLp 2 (x_star, 0))).comp hz_lim,
    (isStationaryPoint_meritF_iff.1 hstat_z).1⟩
/-- Corollary of `iPila_convergence` assuming `IsKLFunction (TauCeti.erealCompositeObj f₀ f₁)`. -/
theorem iPila_convergence_of_isKLFunction (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (hkl : IsKLFunction (TauCeti.erealCompositeObj f₀ f₁))
    (hx_bdd : Bornology.IsBounded (Set.range x)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ ∃ x_star : H,
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (TauCeti.erealCompositeObj f₀ f₁) x_star :=
  iPila_convergence hf₁ hsm hlip hbdd htraj (isKLFunction_meritF hkl) hx_bdd
/-- Corollary of `iPila_convergence` under coercive sublevel sets `HasBoundedSublevels`. -/
theorem iPila_convergence_of_hasBoundedSublevels (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (htraj : IsIPilaTrajectory f₀ f₁ σ δ_ls α_min α_max β_max γ_min γ_max τ x s y_tilde α β γ lam)
    (hkl : IsKLFunction (meritF (TauCeti.erealCompositeObj f₀ f₁)))
    (hsub : HasBoundedSublevels (iPilaMerit f₀ f₁)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ ∃ x_star : H,
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (TauCeti.erealCompositeObj f₀ f₁) x_star :=
  iPila_convergence hf₁ hsm hlip hbdd htraj hkl
    (isBounded_range_fst_of_hasBoundedSublevels_sufficientDecrease hsub
      (iPilaMerit_ne_top_iff.2 htraj.x0_mem)
      (iPila_sufficientDecreaseCond hf₁ hsm hlip htraj)).2
end FiniteDimConvergence
/-- **Intended-domain 2D non-vacuity**: on `EuclideanSpace ℝ (Fin 2)` with `quadSmooth2D` and
`zeroConvex2D`, `x 0 = ![1, -1] ≠ 0`, `τ = 1 > 0`, and `β k = 1 / 2 > 0`, there exists a genuine
`IsIPilaTrajectory` of finite length converging to the unique stationary point `0`. -/
theorem exists_nontrivial_iPila_convergence_2D :
    ∃ (x s y_tilde : ℕ → EuclideanSpace ℝ (Fin 2)) (α β γ lam : ℕ → ℝ),
      x 0 ≠ 0 ∧ (∀ k, 0 < β k) ∧
        IsIPilaTrajectory quadSmooth2D zeroConvex2D (1 / 2) (1 / 2) (1 / 2) 1 1 (1 / 2) 1 1
          x s y_tilde α β γ lam ∧
        Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 0) ∧
        IsStationaryPoint (TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D) 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ one_ne_zero (by change x₀ 0 = 0; rw [h]; rfl)
  let α : ℕ → ℝ := fun _ ↦ 3 / 4; let β : ℕ → ℝ := fun _ ↦ 1 / 2; let γ : ℕ → ℝ := fun _ ↦ 3 / 4
  let T := iPilaCanonicalTrajectory quadSmooth2D zeroConvex2D (1 / 2) (1 / 2) x₀ 0 α β γ
  obtain ⟨hx0, _, htraj⟩ := isIPilaTrajectory_iPilaCanonicalTrajectory quadSmooth2D zeroConvex2D
    (1 / 2) (1 / 2) (1 / 2) 1 1 (1 / 2) 1 1 x₀ 0 α β γ isProperClosedConvex_zeroConvex2D
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) zero_le_one EReal.zero_ne_top (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  obtain ⟨hsum, x_star, hlim, hstat⟩ := iPila_convergence_of_hasBoundedSublevels
    isProperClosedConvex_zeroConvex2D isSmoothOnDomainClosure_quadSmooth2D
    hasLipschitzGradOnDomain_quadSmooth2D isCompositeBoundedBelow_quadSmooth2D htraj
    isKLFunction_meritF_quadComposite2D
    (hasBoundedSublevels_quadLyapunov2D (by norm_num : (0 : ℝ) < 1 / 2))
  rw [(isStationaryPoint_quadComposite2D_iff x_star).1 hstat] at hlim hstat
  exact ⟨T.1, T.2.1, T.2.2.1, α, β, γ, T.2.2.2, hx0.symm ▸ hx₀_ne,
    fun _ ↦ by dsimp [β]; norm_num, htraj, hsum, hlim, hstat⟩
end Convergence
end Papers.arxiv_2302_07545
