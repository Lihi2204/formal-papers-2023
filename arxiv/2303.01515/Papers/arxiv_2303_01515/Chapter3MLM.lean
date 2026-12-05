module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2303_01515.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chapter 3: Method of Lagrangian Multipliers (MLM) for Discrete-Time Optimal Control

Formalization of the discrete-time optimal control and Method of Lagrangian Multipliers (MLM)
gradient theory from Chapter 3 of Wanyu Bian's dissertation
*Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and
Synthesis* (`arXiv:2303.01515v1`), proved under standard Lean axioms.

## Main declarations

- `ocTailDeriv`, `hasFDerivAt_ocRolloutFrom`, `hasGradientAt_ocRolloutFrom_loss`: Fréchet
  derivative and gradient of the terminal state and loss with respect to intermediate states.
- `ocAdjoint_eq_neg_gradient_loss_ocRolloutFrom`, `gradient_loss_ocRolloutFrom_eq_neg_ocAdjoint`,
  `ocAdjoint_eq_neg_gradient`: backward adjoint induction (`eq:everyt`).
- `hasGradientAt_ocLagrangian_multiplier_zero`, `hasGradientAt_ocLagrangian_multiplier_succ`,
  `hasGradientAt_ocLagrangian_state_last`, `hasGradientAt_ocLagrangian_state_castSucc`: first-order
  optimality gradients of the Lagrangian (`eq:ut0`, `eq:ut1`, `eq:lambdaT`, `eq:lambdat`).
- `hasGradientAt_ocLagrangian_update_zero`, `hasGradientAt_ocLagrangian_update_succ`,
  `gradient_ocLagrangian_update_zero_eq`, `gradient_ocLagrangian_update_succ_eq`: coordinatewise
  Lagrangian and rollout-loss gradients (`eq:dtheta0`, `eq:dtheta1`, `eq:dL`).
- `ocRolloutFDeriv`, `hasFDerivAt_ocRollout`, `ocLagrangianFDeriv`, `ocControlGrad`,
  `hasFDerivAt_ocLagrangian_eq_hasFDerivAt_loss_ocRollout`,
  `gradient_ocLagrangian_eq_gradient_loss_ocRollout`: full-control Fréchet derivative and gradient
  equivalence theorem (`thm`).
- `hasGradientAt_half_norm_sq_linear_sub`, `gradient_half_norm_sq_linear_sub`,
  `hasGradientAt_pmriDataFidelity`: Landweber data-fidelity gradient (`eq:m_chp3`, `eq:newbi`,
  `eq:schemeb`).
- `chapter3_mlm_nonvacuous_witness`: concrete two-phase nonlinear optimal control witness with
  nonzero matching gradients.

## Source correspondence

- `tex/chapter3.tex`: Equations `(eq:m_chp3)`, `(eq:newbi)`, `(eq:schemeb)`, `(eq:lag)`,
  `(eq:ut0)`–`(eq:dtheta0)`, Theorem `(thm)`, and Equations `(eq:everyt)`–`(eq:dL)`.
-/

open scoped InnerProductSpace

public section

namespace Papers.arxiv_2303_01515

/-! ### Hilbert-Space Gradient Helpers -/

section GradientHelpers

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem hasGradientAt_comp_hasFDerivAt {f : F → ℝ} {g : E → F} {gradf : F}
    {dg : E →L[ℝ] F} {x : E} (hf : HasGradientAt f gradf (g x)) (hg : HasFDerivAt g dg x) :
    HasGradientAt (fun y ↦ f (g y)) (dg.adjoint gradf) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have hEq : InnerProductSpace.toDual ℝ E (dg.adjoint gradf) =
      (InnerProductSpace.toDual ℝ F gradf).comp dg := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hEq]; exact hf.comp x hg

private theorem hasGradientAt_inner_const_left (w u : E) :
    HasGradientAt (fun v : E ↦ ⟪w, v⟫_ℝ) w u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun v : E ↦ ⟪w, v⟫_ℝ) = ⇑(InnerProductSpace.toDual ℝ E w) :=
    funext fun v ↦ (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E) (x := w) (y := v)).symm
  rw [hfun]; exact (InnerProductSpace.toDual ℝ E w).hasFDerivAt

private theorem hasGradientAt_inner_const_sub {g : E → F} {dg : E →L[ℝ] F} {x : E}
    (w c : F) (hg : HasFDerivAt g dg x) :
    HasGradientAt (fun y ↦ ⟪w, c - g y⟫_ℝ) (-(dg.adjoint w)) x := by
  have hsub : HasFDerivAt (fun y ↦ c - g y) (-dg) x := by
    have h0 := (hasFDerivAt_const c x).sub hg; rwa [zero_sub] at h0
  simpa [map_neg] using hasGradientAt_comp_hasFDerivAt (g := fun y ↦ c - g y)
    (hasGradientAt_inner_const_left w (c - g x)) hsub

private theorem hasGradientAt_add {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h₁ h₂ ⊢; rw [map_add]; exact h₁.add h₂

private theorem hasGradientAt_sub {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y - f₂ y) (g₁ - g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h₁ h₂ ⊢; rw [map_sub]; exact h₁.sub h₂

private theorem hasGradientAt_sum_single {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {g x : E} (t : ι)
    (ht : HasGradientAt (f t) g x) (hconst : ∀ s ≠ t, ∃ c, ∀ y, f s y = c) :
    HasGradientAt (fun y ↦ ∑ s : ι, f s y) g x := by
  classical
  have hsum : HasGradientAt (fun y ↦ ∑ s : ι, f s y) (∑ s : ι, if s = t then g else 0) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : (fun y ↦ ∑ s : ι, f s y) = ∑ s : ι, f s :=
      funext fun y ↦ (Finset.sum_apply y Finset.univ f).symm
    rw [hfun, map_sum]
    refine HasFDerivAt.sum fun s _ ↦ ?_
    by_cases hst : s = t
    · subst hst; simpa using (hasGradientAt_iff_hasFDerivAt).mp ht
    · obtain ⟨c, hc⟩ := hconst s hst
      have hs : f s = fun _ ↦ c := funext hc
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst), map_zero, hs]
      exact hasFDerivAt_const c x
  simpa using hsum

private theorem hasFDerivAt_inner_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : G → F} {dg : G →L[ℝ] F} {x : G} (w : F) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y ↦ ⟪w, g y⟫_ℝ) ((InnerProductSpace.toDual ℝ F w).comp dg) x := by
  have hEq : (fun y ↦ ⟪w, g y⟫_ℝ) = ⇑(InnerProductSpace.toDual ℝ F w) ∘ g :=
    funext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply]
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ F w).hasFDerivAt (x := g x)).comp x hg

private theorem hasFDerivAt_snd_of_coprod {H P : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : H → P → H} {du : H →L[ℝ] H} {dθ : P →L[ℝ] H} {u : H} {θ : P}
    (hg : HasFDerivAt (fun p : H × P ↦ g p.1 p.2) (du.coprod dθ) (u, θ)) :
    HasFDerivAt (fun v ↦ g u v) dθ θ := by
  have hdEq : dθ = (du.coprod dθ).comp ((0 : P →L[ℝ] H).prod (ContinuousLinearMap.id ℝ P)) := by
    ext v; simp
  rw [hdEq]
  exact hg.comp θ ((hasFDerivAt_const u θ).prodMk (hasFDerivAt_id θ))

private theorem ocLagrangian_split {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℕ} (ℓ : H → ℝ) (g₀ : P → H) (g : H → P → H)
    (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H) :
    ocLagrangian ℓ g₀ g U Θ Λ =
      ℓ (U (Fin.last T)) + (∑ k : Fin (T + 1), ⟪Λ k, U k⟫_ℝ) - ⟪Λ 0, g₀ (Θ 0)⟫_ℝ -
        ∑ s : Fin T, ⟪Λ s.succ, g (U s.castSucc) (Θ s.succ)⟫_ℝ := by
  rw [ocLagrangian_def]
  simp_rw [inner_sub_right, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun k : Fin (T + 1) ↦ ⟪Λ k, U k⟫_ℝ)]
  ring

end GradientHelpers

/-! ### Tail Rollout Derivative and Backward Adjoint Induction -/

section TailDerivative

variable {H P : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Composition of state Jacobians propagating perturbations from phase `t` to phase `T`. -/
def ocTailDeriv {T : ℕ} (du : Fin T → (H →L[ℝ] H)) : Fin (T + 1) → (H →L[ℝ] H) :=
  Fin.reverseInduction (ContinuousLinearMap.id ℝ H) (fun t tailDeriv ↦ tailDeriv.comp (du t))

/-- Definitional equation for `ocTailDeriv`. -/
theorem ocTailDeriv_def {T : ℕ} (du : Fin T → (H →L[ℝ] H)) :
    ocTailDeriv du =
      Fin.reverseInduction (ContinuousLinearMap.id ℝ H)
        (fun t tailDeriv ↦ tailDeriv.comp (du t)) := by rfl

/-- At the terminal phase, the tail Jacobian is the identity map. -/
@[simp]
theorem ocTailDeriv_last {T : ℕ} (du : Fin T → (H →L[ℝ] H)) :
    ocTailDeriv du (Fin.last T) = ContinuousLinearMap.id ℝ H := by simp [ocTailDeriv_def]

/-- Backward recursion for the tail Jacobian from phase `t + 1` to phase `t`. -/
@[simp]
theorem ocTailDeriv_castSucc {T : ℕ} (du : Fin T → (H →L[ℝ] H)) (t : Fin T) :
    ocTailDeriv du t.castSucc = (ocTailDeriv du t.succ).comp (du t) := by simp [ocTailDeriv_def]

/-- Fréchet derivative of `v ↦ ocRolloutFrom g Θ t v` along the trajectory `ocRollout g₀ g Θ`. -/
theorem hasFDerivAt_ocRolloutFrom {T : ℕ} {g₀ : P → H} {g : H → P → H} {Θ : ControlSeq T P}
    {du : Fin T → (H →L[ℝ] H)}
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (t : Fin (T + 1)) :
    HasFDerivAt (fun v ↦ ocRolloutFrom g Θ t v) (ocTailDeriv du t) (ocRollout g₀ g Θ t) := by
  induction t using Fin.reverseInduction with
  | last =>
    rw [show (fun v ↦ ocRolloutFrom g Θ (Fin.last T) v) = id from funext (ocRolloutFrom_last g Θ),
      ocTailDeriv_last]
    exact hasFDerivAt_id _
  | cast t ih =>
    have hfun : (fun v ↦ ocRolloutFrom g Θ t.castSucc v) =
        (fun w ↦ ocRolloutFrom g Θ t.succ w) ∘ (fun v ↦ g v (Θ t.succ)) :=
      funext (ocRolloutFrom_castSucc g Θ t)
    rw [hfun, ocTailDeriv_castSucc]
    exact (by simpa [ocRollout_succ] using ih :
      HasFDerivAt (fun w ↦ ocRolloutFrom g Θ t.succ w) (ocTailDeriv du t.succ)
        (g (ocRollout g₀ g Θ t.castSucc) (Θ t.succ))).comp (ocRollout g₀ g Θ t.castSucc) (hdu t)

end TailDerivative

section BackwardAdjoint

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {T : ℕ} {ℓ : H → ℝ} {g₀ : P → H} {g : H → P → H}
  {Θ : ControlSeq T P} {gradLoss : H} {du : Fin T → (H →L[ℝ] H)}

/-- Gradient of the terminal loss composed with the tail rollout at phase `t`. -/
theorem hasGradientAt_ocRolloutFrom_loss
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (t : Fin (T + 1)) :
    HasGradientAt (fun v ↦ ℓ (ocRolloutFrom g Θ t v))
      ((ocTailDeriv du t).adjoint gradLoss) (ocRollout g₀ g Θ t) :=
  hasGradientAt_comp_hasFDerivAt (by simpa [ocRolloutFrom_ocRollout] using hℓ)
    (hasFDerivAt_ocRolloutFrom hdu t)

/-- Backward adjoint induction: along the forward trajectory `ocRollout g₀ g Θ`, the negative
adjoint multiplier `-(ocAdjoint gradLoss du t)` is the gradient of the terminal loss with respect
to the intermediate state at phase `t`. -/
theorem ocAdjoint_eq_neg_gradient_loss_ocRolloutFrom
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (t : Fin (T + 1)) :
    HasGradientAt (fun v ↦ ℓ (ocRolloutFrom g Θ t v))
      (-(ocAdjoint gradLoss du t)) (ocRollout g₀ g Θ t) := by
  induction t using Fin.reverseInduction with
  | last => simpa [ocRolloutFrom_last, ocAdjoint_last] using hℓ
  | cast t ih =>
    have hfun : (fun v ↦ ℓ (ocRolloutFrom g Θ t.castSucc v)) =
        fun v ↦ (fun w ↦ ℓ (ocRolloutFrom g Θ t.succ w)) (g v (Θ t.succ)) :=
      funext fun v ↦ congrArg ℓ (ocRolloutFrom_castSucc g Θ t v)
    rw [hfun, ocAdjoint_castSucc]
    have hstep : HasGradientAt (fun w ↦ ℓ (ocRolloutFrom g Θ t.succ w))
        (-(ocAdjoint gradLoss du t.succ)) (g (ocRollout g₀ g Θ t.castSucc) (Θ t.succ)) := by
      simpa [ocRollout_succ] using ih
    simpa [map_neg] using
      hasGradientAt_comp_hasFDerivAt (g := fun v ↦ g v (Θ t.succ)) hstep (hdu t)

/-- Gradient equality form of the backward adjoint induction. -/
theorem gradient_loss_ocRolloutFrom_eq_neg_ocAdjoint
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (t : Fin (T + 1)) :
    gradient (fun v ↦ ℓ (ocRolloutFrom g Θ t v)) (ocRollout g₀ g Θ t) =
      -(ocAdjoint gradLoss du t) :=
  (ocAdjoint_eq_neg_gradient_loss_ocRolloutFrom hℓ hdu t).gradient

/-- The adjoint multiplier equals the negative intermediate-state gradient of the terminal loss. -/
theorem ocAdjoint_eq_neg_gradient
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (t : Fin (T + 1)) :
    ocAdjoint gradLoss du t =
      -gradient (fun v ↦ ℓ (ocRolloutFrom g Θ t v)) (ocRollout g₀ g Θ t) := by
  rw [gradient_loss_ocRolloutFrom_eq_neg_ocAdjoint hℓ hdu t, neg_neg]

end BackwardAdjoint

/-! ### First-Order Optimality Gradients in Multipliers and States -/

section FirstOrderOptimality

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gradient of the Lagrangian with respect to the initial multiplier `Λ 0`. -/
theorem hasGradientAt_ocLagrangian_multiplier_zero {T : ℕ} (ℓ : H → ℝ) (g₀ : P → H)
    (g : H → P → H) (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H) :
    HasGradientAt (fun v ↦ ocLagrangian ℓ g₀ g U Θ (Function.update Λ 0 v))
      (U 0 - g₀ (Θ 0)) (Λ 0) := by
  have hfun : (fun v ↦ ocLagrangian ℓ g₀ g U Θ (Function.update Λ 0 v)) =
      fun v ↦ ℓ (U (Fin.last T)) + ⟪U 0 - g₀ (Θ 0), v⟫_ℝ +
        ∑ s : Fin T, ⟪Λ s.succ, U s.succ - g (U s.castSucc) (Θ s.succ)⟫_ℝ := funext fun v ↦ by
    rw [ocLagrangian_def, Function.update_self, real_inner_comm]
    exact congrArg (_ + ·)
      (Finset.sum_congr rfl fun s _ ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero s)])
  rw [hfun]
  simpa using hasGradientAt_add (hasGradientAt_add (hasGradientAt_const (Λ 0) _)
    (hasGradientAt_inner_const_left (U 0 - g₀ (Θ 0)) (Λ 0))) (hasGradientAt_const (Λ 0) _)

/-- Gradient of the Lagrangian with respect to the multiplier `Λ t.succ`. -/
theorem hasGradientAt_ocLagrangian_multiplier_succ {T : ℕ} (ℓ : H → ℝ) (g₀ : P → H)
    (g : H → P → H) (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H)
    (t : Fin T) :
    HasGradientAt (fun v ↦ ocLagrangian ℓ g₀ g U Θ (Function.update Λ t.succ v))
      (U t.succ - g (U t.castSucc) (Θ t.succ)) (Λ t.succ) := by
  have hfun : (fun v ↦ ocLagrangian ℓ g₀ g U Θ (Function.update Λ t.succ v)) =
      fun v ↦ (ℓ (U (Fin.last T)) + ⟪Λ 0, U 0 - g₀ (Θ 0)⟫_ℝ) +
        ∑ s : Fin T,
          ⟪Function.update Λ t.succ v s.succ, U s.succ - g (U s.castSucc) (Θ s.succ)⟫_ℝ :=
    funext fun v ↦ by rw [ocLagrangian_def, Function.update_of_ne (Fin.succ_ne_zero t).symm]
  rw [hfun]
  have hsum : HasGradientAt (fun v ↦ ∑ s : Fin T,
        ⟪Function.update Λ t.succ v s.succ, U s.succ - g (U s.castSucc) (Θ s.succ)⟫_ℝ)
      (U t.succ - g (U t.castSucc) (Θ t.succ)) (Λ t.succ) :=
    hasGradientAt_sum_single t
      (by simpa [Function.update_self, real_inner_comm] using
        hasGradientAt_inner_const_left (U t.succ - g (U t.castSucc) (Θ t.succ)) (Λ t.succ))
      fun s hst ↦ ⟨_, fun v ↦ by rw [Function.update_of_ne ((Fin.succ_injective _).ne hst)]⟩
  simpa using hasGradientAt_add (hasGradientAt_const (Λ t.succ) _) hsum

/-- Gradient of the Lagrangian with respect to the terminal state `U (Fin.last T)`. -/
theorem hasGradientAt_ocLagrangian_state_last {T : ℕ} {ℓ : H → ℝ} {gradLoss : H}
    (g₀ : P → H) (g : H → P → H) (U : Fin (T + 1) → H) (Θ : ControlSeq T P)
    (Λ : Fin (T + 1) → H) (hℓ : HasGradientAt ℓ gradLoss (U (Fin.last T))) :
    HasGradientAt (fun v ↦ ocLagrangian ℓ g₀ g (Function.update U (Fin.last T) v) Θ Λ)
      (gradLoss + Λ (Fin.last T)) (U (Fin.last T)) := by
  have hfun : (fun v ↦ ocLagrangian ℓ g₀ g (Function.update U (Fin.last T) v) Θ Λ) =
      fun v ↦ (ℓ v + ∑ k : Fin (T + 1), ⟪Λ k, Function.update U (Fin.last T) v k⟫_ℝ) -
        (⟪Λ 0, g₀ (Θ 0)⟫_ℝ + ∑ s : Fin T, ⟪Λ s.succ, g (U s.castSucc) (Θ s.succ)⟫_ℝ) :=
    funext fun v ↦ by
      rw [ocLagrangian_split, Function.update_self]
      have hdyn : ∑ s : Fin T,
          ⟪Λ s.succ, g (Function.update U (Fin.last T) v s.castSucc) (Θ s.succ)⟫_ℝ =
          ∑ s : Fin T, ⟪Λ s.succ, g (U s.castSucc) (Θ s.succ)⟫_ℝ :=
        Finset.sum_congr rfl fun s _ ↦ by rw [Function.update_of_ne (Fin.castSucc_lt_last s).ne]
      rw [hdyn]
      ring
  rw [hfun]
  have hsum : HasGradientAt (fun v ↦ ∑ k : Fin (T + 1), ⟪Λ k, Function.update U (Fin.last T) v k⟫_ℝ)
      (Λ (Fin.last T)) (U (Fin.last T)) :=
    hasGradientAt_sum_single (Fin.last T)
      (by simpa [Function.update_self] using hasGradientAt_inner_const_left (Λ (Fin.last T)) _)
      fun k hk ↦ ⟨_, fun v ↦ by rw [Function.update_of_ne hk]⟩
  simpa using hasGradientAt_sub (hasGradientAt_add hℓ hsum) (hasGradientAt_const _ _)

/-- Gradient of the Lagrangian with respect to an intermediate state `U t.castSucc`. -/
theorem hasGradientAt_ocLagrangian_state_castSucc {T : ℕ} (ℓ : H → ℝ) (g₀ : P → H)
    {g : H → P → H} (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H)
    (t : Fin T) {dut : H →L[ℝ] H}
    (hdu : HasFDerivAt (fun v ↦ g v (Θ t.succ)) dut (U t.castSucc)) :
    HasGradientAt (fun v ↦ ocLagrangian ℓ g₀ g (Function.update U t.castSucc v) Θ Λ)
      (Λ t.castSucc - dut.adjoint (Λ t.succ)) (U t.castSucc) := by
  have hfun : (fun v ↦ ocLagrangian ℓ g₀ g (Function.update U t.castSucc v) Θ Λ) =
      fun v ↦ ((ℓ (U (Fin.last T)) - ⟪Λ 0, g₀ (Θ 0)⟫_ℝ) +
        ∑ k : Fin (T + 1), ⟪Λ k, Function.update U t.castSucc v k⟫_ℝ) -
        ∑ s : Fin T,
          ⟪Λ s.succ, g (Function.update U t.castSucc v s.castSucc) (Θ s.succ)⟫_ℝ :=
    funext fun v ↦ by
      rw [ocLagrangian_split, Function.update_of_ne (Fin.castSucc_lt_last t).ne']; ring
  rw [hfun]
  have hlin : HasGradientAt (fun v ↦ ∑ k : Fin (T + 1), ⟪Λ k, Function.update U t.castSucc v k⟫_ℝ)
      (Λ t.castSucc) (U t.castSucc) :=
    hasGradientAt_sum_single t.castSucc
      (by simpa [Function.update_self] using hasGradientAt_inner_const_left (Λ t.castSucc) _)
      fun k hk ↦ ⟨_, fun v ↦ by rw [Function.update_of_ne hk]⟩
  have hdyn : HasGradientAt (fun v ↦ ∑ s : Fin T,
        ⟪Λ s.succ, g (Function.update U t.castSucc v s.castSucc) (Θ s.succ)⟫_ℝ)
      (dut.adjoint (Λ t.succ)) (U t.castSucc) := by
    refine hasGradientAt_sum_single t ?_ fun s hst ↦ ⟨_, fun v ↦ by
      rw [Function.update_of_ne ((Fin.castSucc_injective _).ne hst)]⟩
    simpa [Function.update_self] using
      hasGradientAt_comp_hasFDerivAt (g := fun v ↦ g v (Θ t.succ))
        (hasGradientAt_inner_const_left (Λ t.succ) (g (U t.castSucc) (Θ t.succ))) hdu
  simpa using hasGradientAt_sub
    (hasGradientAt_add (hasGradientAt_const (U t.castSucc) _) hlin) hdyn

end FirstOrderOptimality

/-! ### Coordinatewise Control Gradients -/

section CoordinatewiseRollout

variable {H P : Type*}

/-- Tail rollouts agree from phase `t` onward whenever controls agree strictly after `t`. -/
theorem ocRolloutFrom_congr_ge {T : ℕ} (g : H → P → H) {Θ₁ Θ₂ : ControlSeq T P}
    {t : Fin (T + 1)} (hΘ : ∀ s : Fin T, t ≤ s.castSucc → Θ₁ s.succ = Θ₂ s.succ) (v : H) :
    ocRolloutFrom g Θ₁ t v = ocRolloutFrom g Θ₂ t v := by
  induction t using Fin.reverseInduction generalizing v with
  | last => simp [ocRolloutFrom_last]
  | cast t ih =>
    rw [ocRolloutFrom_castSucc, ocRolloutFrom_castSucc, hΘ t le_rfl]
    exact ih (fun s hs ↦ hΘ s (le_trans (Fin.castSucc_le_succ t) hs)) _

private theorem ocRollout_congr_le {T : ℕ} (g₀ : P → H) (g : H → P → H)
    {Θ₁ Θ₂ : ControlSeq T P} {r : Fin (T + 1)}
    (hΘ : ∀ k : Fin (T + 1), k ≤ r → Θ₁ k = Θ₂ k) :
    ocRollout g₀ g Θ₁ r = ocRollout g₀ g Θ₂ r := by
  induction r using Fin.induction with
  | zero => rw [ocRollout_zero, ocRollout_zero, hΘ 0 le_rfl]
  | succ s ih =>
    rw [ocRollout_succ, ocRollout_succ, hΘ s.succ le_rfl,
      ih (fun k hk ↦ hΘ k (le_trans hk (Fin.castSucc_le_succ s)))]

/-- Updating only `θ(0)` propagates to the terminal state via `ocRolloutFrom` from phase `0`. -/
theorem ocRollout_update_zero_last {T : ℕ} (g₀ : P → H) (g : H → P → H)
    (Θ : ControlSeq T P) (v : P) :
    ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp 0 v)) (Fin.last T) =
      ocRolloutFrom g Θ 0 (g₀ v) := by
  let Θ' : ControlSeq T P := WithLp.toLp 2 (Function.update Θ.ofLp 0 v)
  rw [← ocRolloutFrom_ocRollout g₀ g Θ' 0, ocRollout_zero, show Θ' 0 = v by simp [Θ']]
  exact ocRolloutFrom_congr_ge g (fun s _ ↦ by simp [Θ']) (g₀ v)

/-- Updating only `θ(t + 1)` leaves the state at phase `t` unchanged and propagates to the
terminal state via `ocRolloutFrom` from phase `t + 1`. -/
theorem ocRollout_update_succ_last {T : ℕ} (g₀ : P → H) (g : H → P → H)
    (Θ : ControlSeq T P) (t : Fin T) (v : P) :
    ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) (Fin.last T) =
      ocRolloutFrom g Θ t.succ (g (ocRollout g₀ g Θ t.castSucc) v) := by
  let Θ' : ControlSeq T P := WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)
  have hprefix : ocRollout g₀ g Θ' t.castSucc = ocRollout g₀ g Θ t.castSucc :=
    ocRollout_congr_le g₀ g fun k hk ↦ by
      simp [Θ', Function.update_of_ne (lt_of_le_of_lt hk (Fin.castSucc_lt_succ (i := t))).ne]
  rw [← ocRolloutFrom_ocRollout g₀ g Θ' t.succ, ocRollout_succ, hprefix,
    show Θ' t.succ = v by simp [Θ']]
  exact ocRolloutFrom_congr_ge g (fun s hs ↦ by
    simp [Θ', Function.update_of_ne (lt_of_le_of_lt hs (Fin.castSucc_lt_succ (i := s))).ne']) _

end CoordinatewiseRollout

section CoordinatewiseGradients

variable {H P : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
variable {T : ℕ} {ℓ : H → ℝ} {g₀ : P → H} {g : H → P → H}
  {Θ : ControlSeq T P} {gradLoss : H} {du : Fin T → (H →L[ℝ] H)}

/-- Gradient of the Lagrangian with respect to the initial control `θ(0)`. -/
theorem hasGradientAt_ocLagrangian_update_zero (ℓ : H → ℝ) (g : H → P → H)
    (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H)
    {dθ₀ : P →L[ℝ] H} (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0)) :
    HasGradientAt
      (fun v ↦ ocLagrangian ℓ g₀ g U (WithLp.toLp 2 (Function.update Θ.ofLp 0 v)) Λ)
      (-(dθ₀.adjoint (Λ 0))) (Θ 0) := by
  have hfun : (fun v ↦ ocLagrangian ℓ g₀ g U (WithLp.toLp 2 (Function.update Θ.ofLp 0 v)) Λ) =
      fun v ↦ ℓ (U (Fin.last T)) + ⟪Λ 0, U 0 - g₀ v⟫_ℝ +
        ∑ s : Fin T, ⟪Λ s.succ, U s.succ - g (U s.castSucc) (Θ s.succ)⟫_ℝ :=
    funext fun v ↦ by rw [ocLagrangian_def]; simp
  rw [hfun]
  simpa using hasGradientAt_add (hasGradientAt_add (hasGradientAt_const (Θ 0) _)
    (hasGradientAt_inner_const_sub (Λ 0) (U 0) hg₀)) (hasGradientAt_const (Θ 0) _)

/-- Gradient of the rollout terminal loss with respect to the initial control `θ(0)`. -/
theorem hasGradientAt_loss_ocRollout_update_zero {dθ₀ : P →L[ℝ] H}
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0)) :
    HasGradientAt
      (fun v ↦ ℓ (ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp 0 v)) (Fin.last T)))
      (-(dθ₀.adjoint (ocAdjoint gradLoss du 0))) (Θ 0) := by
  rw [show (fun v ↦
      ℓ (ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp 0 v)) (Fin.last T))) =
      fun v ↦ ℓ (ocRolloutFrom g Θ 0 (g₀ v)) from
    funext fun v ↦ congrArg ℓ (ocRollout_update_zero_last g₀ g Θ v)]
  have h0 : HasGradientAt (fun u ↦ ℓ (ocRolloutFrom g Θ 0 u))
      (-(ocAdjoint gradLoss du 0)) (g₀ (Θ 0)) := by
    simpa [ocRollout_zero] using ocAdjoint_eq_neg_gradient_loss_ocRolloutFrom hℓ hdu 0
  simpa [map_neg] using hasGradientAt_comp_hasFDerivAt h0 hg₀

/-- Coordinatewise gradient equivalence at the initial control `θ(0)`. -/
theorem gradient_ocLagrangian_update_zero_eq {dθ₀ : P →L[ℝ] H}
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0)) :
    gradient (fun v ↦ ocLagrangian ℓ g₀ g (ocRollout g₀ g Θ)
        (WithLp.toLp 2 (Function.update Θ.ofLp 0 v)) (ocAdjoint gradLoss du)) (Θ 0) =
      gradient (fun v ↦
        ℓ (ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp 0 v)) (Fin.last T))) (Θ 0) := by
  rw [(hasGradientAt_ocLagrangian_update_zero ℓ g (ocRollout g₀ g Θ) Θ
        (ocAdjoint gradLoss du) hg₀).gradient,
      (hasGradientAt_loss_ocRollout_update_zero hℓ hdu hg₀).gradient]

/-- Gradient of the Lagrangian with respect to the control `θ(t + 1)`. -/
theorem hasGradientAt_ocLagrangian_update_succ (ℓ : H → ℝ) (g₀ : P → H)
    (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H)
    (t : Fin T) {dθt : P →L[ℝ] H}
    (hdθ : HasFDerivAt (fun v ↦ g (U t.castSucc) v) dθt (Θ t.succ)) :
    HasGradientAt
      (fun v ↦ ocLagrangian ℓ g₀ g U (WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) Λ)
      (-(dθt.adjoint (Λ t.succ))) (Θ t.succ) := by
  have hfun : (fun v ↦ ocLagrangian ℓ g₀ g U (WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) Λ) =
      fun v ↦ (ℓ (U (Fin.last T)) + ⟪Λ 0, U 0 - g₀ (Θ 0)⟫_ℝ) +
        ∑ s : Fin T, ⟪Λ s.succ, U s.succ - g (U s.castSucc)
          ((WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) s.succ)⟫_ℝ :=
    funext fun v ↦ by rw [ocLagrangian_def]; simp [Function.update_of_ne (Fin.succ_ne_zero t).symm]
  rw [hfun]
  have hsum : HasGradientAt (fun v ↦ ∑ s : Fin T, ⟪Λ s.succ, U s.succ - g (U s.castSucc)
        ((WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) s.succ)⟫_ℝ)
      (-(dθt.adjoint (Λ t.succ))) (Θ t.succ) :=
    hasGradientAt_sum_single t
      (by simpa using hasGradientAt_inner_const_sub (Λ t.succ) (U t.succ) hdθ)
      fun s hst ↦ ⟨⟪Λ s.succ, U s.succ - g (U s.castSucc) (Θ s.succ)⟫_ℝ, fun v ↦ by
        simp [Function.update_of_ne ((Fin.succ_injective _).ne hst)]⟩
  simpa using hasGradientAt_add (hasGradientAt_const (Θ t.succ) _) hsum

/-- Gradient of the rollout terminal loss with respect to the control `θ(t + 1)`. -/
theorem hasGradientAt_loss_ocRollout_update_succ (t : Fin T) {dθt : P →L[ℝ] H}
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (hdθ : HasFDerivAt (fun v ↦ g (ocRollout g₀ g Θ t.castSucc) v) dθt (Θ t.succ)) :
    HasGradientAt
      (fun v ↦ ℓ (ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) (Fin.last T)))
      (-(dθt.adjoint (ocAdjoint gradLoss du t.succ))) (Θ t.succ) := by
  rw [show (fun v ↦
      ℓ (ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) (Fin.last T))) =
      fun v ↦ ℓ (ocRolloutFrom g Θ t.succ (g (ocRollout g₀ g Θ t.castSucc) v)) from
    funext fun v ↦ congrArg ℓ (ocRollout_update_succ_last g₀ g Θ t v)]
  have ht : HasGradientAt (fun u ↦ ℓ (ocRolloutFrom g Θ t.succ u))
      (-(ocAdjoint gradLoss du t.succ)) (g (ocRollout g₀ g Θ t.castSucc) (Θ t.succ)) := by
    simpa [ocRollout_succ] using ocAdjoint_eq_neg_gradient_loss_ocRolloutFrom hℓ hdu t.succ
  simpa [map_neg] using
    hasGradientAt_comp_hasFDerivAt (g := fun v ↦ g (ocRollout g₀ g Θ t.castSucc) v) ht hdθ

/-- Coordinatewise gradient equivalence at the control `θ(t + 1)`. -/
theorem gradient_ocLagrangian_update_succ_eq (t : Fin T) {dθt : P →L[ℝ] H}
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hdu : ∀ s : Fin T,
      HasFDerivAt (fun v ↦ g v (Θ s.succ)) (du s) (ocRollout g₀ g Θ s.castSucc))
    (hdθ : HasFDerivAt (fun v ↦ g (ocRollout g₀ g Θ t.castSucc) v) dθt (Θ t.succ)) :
    gradient (fun v ↦ ocLagrangian ℓ g₀ g (ocRollout g₀ g Θ)
        (WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) (ocAdjoint gradLoss du)) (Θ t.succ) =
      gradient (fun v ↦
        ℓ (ocRollout g₀ g (WithLp.toLp 2 (Function.update Θ.ofLp t.succ v)) (Fin.last T)))
        (Θ t.succ) := by
  rw [(hasGradientAt_ocLagrangian_update_succ ℓ g₀ (ocRollout g₀ g Θ) Θ
        (ocAdjoint gradLoss du) t hdθ).gradient,
      (hasGradientAt_loss_ocRollout_update_succ t hℓ hdu hdθ).gradient]

end CoordinatewiseGradients

/-! ### Full Control-Sequence Derivative and Gradient Equivalence -/

section FullControlFDeriv

variable {H P : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Forward sensitivity `D_Θ u(t) : ControlSeq T P →L[ℝ] H` of the rollout with respect to `Θ`. -/
def ocRolloutFDeriv {T : ℕ} (dθ₀ : P →L[ℝ] H) (du : Fin T → (H →L[ℝ] H))
    (dθ : Fin T → (P →L[ℝ] H)) : Fin (T + 1) → (ControlSeq T P →L[ℝ] H) :=
  Fin.induction (dθ₀.comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) 0))
    (fun s dPrev ↦
      ((du s).coprod (dθ s)).comp (dPrev.prod (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) s.succ)))

/-- Definitional equation for `ocRolloutFDeriv`. -/
theorem ocRolloutFDeriv_def {T : ℕ} (dθ₀ : P →L[ℝ] H) (du : Fin T → (H →L[ℝ] H))
    (dθ : Fin T → (P →L[ℝ] H)) :
    ocRolloutFDeriv dθ₀ du dθ =
      Fin.induction (dθ₀.comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) 0))
        (fun s dPrev ↦ ((du s).coprod (dθ s)).comp
          (dPrev.prod (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) s.succ))) := by rfl

/-- Initial-phase value of `ocRolloutFDeriv`. -/
@[simp]
theorem ocRolloutFDeriv_zero {T : ℕ} (dθ₀ : P →L[ℝ] H) (du : Fin T → (H →L[ℝ] H))
    (dθ : Fin T → (P →L[ℝ] H)) :
    ocRolloutFDeriv dθ₀ du dθ 0 = dθ₀.comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) 0) := by
  simp [ocRolloutFDeriv_def]

/-- Forward recursion step of `ocRolloutFDeriv`. -/
@[simp]
theorem ocRolloutFDeriv_succ {T : ℕ} (dθ₀ : P →L[ℝ] H) (du : Fin T → (H →L[ℝ] H))
    (dθ : Fin T → (P →L[ℝ] H)) (s : Fin T) :
    ocRolloutFDeriv dθ₀ du dθ s.succ =
      ((du s).coprod (dθ s)).comp ((ocRolloutFDeriv dθ₀ du dθ s.castSucc).prod
        (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) s.succ)) := by simp [ocRolloutFDeriv_def]

/-- Fréchet derivative of the state rollout `Θ' ↦ ocRollout g₀ g Θ' t` at `Θ`. -/
theorem hasFDerivAt_ocRollout {T : ℕ} {g₀ : P → H} {g : H → P → H} {Θ : ControlSeq T P}
    {dθ₀ : P →L[ℝ] H} {du : Fin T → (H →L[ℝ] H)} {dθ : Fin T → (P →L[ℝ] H)}
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0))
    (hg : ∀ s : Fin T,
      HasFDerivAt (fun p : H × P ↦ g p.1 p.2) ((du s).coprod (dθ s))
        (ocRollout g₀ g Θ s.castSucc, Θ s.succ))
    (t : Fin (T + 1)) :
    HasFDerivAt (fun Θ' ↦ ocRollout g₀ g Θ' t) (ocRolloutFDeriv dθ₀ du dθ t) Θ := by
  induction t using Fin.induction with
  | zero =>
    rw [show (fun Θ' : ControlSeq T P ↦ ocRollout g₀ g Θ' 0) =
        fun Θ' ↦ g₀ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T + 1) ↦ P) 0 Θ') from
      funext fun Θ' ↦ by simp [ocRollout_zero], ocRolloutFDeriv_zero]
    exact hg₀.comp Θ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T + 1) ↦ P) 0).hasFDerivAt
  | succ s ih =>
    rw [show (fun Θ' : ControlSeq T P ↦ ocRollout g₀ g Θ' s.succ) =
        (fun p : H × P ↦ g p.1 p.2) ∘ (fun Θ' ↦ (ocRollout g₀ g Θ' s.castSucc,
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T + 1) ↦ P) s.succ Θ')) from
      funext fun Θ' ↦ by simp [ocRollout_succ], ocRolloutFDeriv_succ]
    exact (hg s).comp Θ
      (ih.prodMk (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T + 1) ↦ P) s.succ).hasFDerivAt)

end FullControlFDeriv

section FullControlEquivalence

variable {H P : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Explicit Fréchet derivative of the Lagrangian with respect to the full control sequence `Θ`. -/
noncomputable def ocLagrangianFDeriv {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) : StrongDual ℝ (ControlSeq T P) :=
  -((InnerProductSpace.toDual ℝ H (Λ 0)).comp
      (dθ₀.comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) 0))) -
    ∑ s : Fin T, (InnerProductSpace.toDual ℝ H (Λ s.succ)).comp
      ((dθ s).comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) s.succ))

/-- Definitional equation for `ocLagrangianFDeriv`. -/
theorem ocLagrangianFDeriv_def {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) :
    ocLagrangianFDeriv dθ₀ dθ Λ =
      -((InnerProductSpace.toDual ℝ H (Λ 0)).comp
          (dθ₀.comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) 0))) -
        ∑ s : Fin T, (InnerProductSpace.toDual ℝ H (Λ s.succ)).comp
          ((dθ s).comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) s.succ)) := by rfl

/-- Evaluation of `ocLagrangianFDeriv` on a control perturbation `δΘ`. -/
@[simp]
theorem ocLagrangianFDeriv_apply {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) (δΘ : ControlSeq T P) :
    ocLagrangianFDeriv dθ₀ dθ Λ δΘ =
      -⟪Λ 0, dθ₀ (δΘ 0)⟫_ℝ - ∑ s : Fin T, ⟪Λ s.succ, dθ s (δΘ s.succ)⟫_ℝ := by
  simp [ocLagrangianFDeriv_def, InnerProductSpace.toDual_apply_apply]

/-- Fréchet derivative of `Θ' ↦ ocLagrangian ℓ g₀ g U Θ' Λ` at `Θ` for fixed `U` and `Λ`. -/
theorem hasFDerivAt_ocLagrangian {T : ℕ} (ℓ : H → ℝ) {g₀ : P → H} {g : H → P → H}
    (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H)
    {dθ₀ : P →L[ℝ] H} {dθ : Fin T → (P →L[ℝ] H)}
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0))
    (hdθ : ∀ s : Fin T, HasFDerivAt (fun v ↦ g (U s.castSucc) v) (dθ s) (Θ s.succ)) :
    HasFDerivAt (fun Θ' ↦ ocLagrangian ℓ g₀ g U Θ' Λ) (ocLagrangianFDeriv dθ₀ dθ Λ) Θ := by
  rw [show (fun Θ' ↦ ocLagrangian ℓ g₀ g U Θ' Λ) =
      fun Θ' ↦ (ℓ (U (Fin.last T)) + ∑ k : Fin (T + 1), ⟪Λ k, U k⟫_ℝ) -
        ⟪Λ 0, g₀ (Θ' 0)⟫_ℝ - ∑ s : Fin T, ⟪Λ s.succ, g (U s.castSucc) (Θ' s.succ)⟫_ℝ from
    funext fun Θ' ↦ ocLagrangian_split ℓ g₀ g U Θ' Λ]
  have h0 := hasFDerivAt_inner_comp (Λ 0)
    (hg₀.comp Θ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T + 1) ↦ P) 0).hasFDerivAt)
  have hsum : HasFDerivAt
      (fun Θ' : ControlSeq T P ↦ ∑ s : Fin T, ⟪Λ s.succ, g (U s.castSucc) (Θ' s.succ)⟫_ℝ)
      (∑ s : Fin T, (InnerProductSpace.toDual ℝ H (Λ s.succ)).comp
        ((dθ s).comp (PiLp.proj 2 (fun _ : Fin (T + 1) ↦ P) s.succ))) Θ := by
    rw [show (fun Θ' : ControlSeq T P ↦
          ∑ s : Fin T, ⟪Λ s.succ, g (U s.castSucc) (Θ' s.succ)⟫_ℝ) =
        ∑ s : Fin T, fun Θ' : ControlSeq T P ↦ ⟪Λ s.succ, g (U s.castSucc) (Θ' s.succ)⟫_ℝ from
      funext fun Θ' ↦ by rw [Finset.sum_apply]]
    exact HasFDerivAt.sum fun s _ ↦ hasFDerivAt_inner_comp (Λ s.succ)
      ((hdθ s).comp Θ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (T + 1) ↦ P) s.succ).hasFDerivAt)
  have htotal := ((hasFDerivAt_const
      (ℓ (U (Fin.last T)) + ∑ k : Fin (T + 1), ⟪Λ k, U k⟫_ℝ) Θ).sub h0).sub hsum
  rw [ocLagrangianFDeriv_def]; rwa [zero_sub] at htotal

private theorem inner_ocAdjoint_ocRolloutFDeriv {T : ℕ} (gradLoss : H) (dθ₀ : P →L[ℝ] H)
    (du : Fin T → (H →L[ℝ] H)) (dθ : Fin T → (P →L[ℝ] H))
    (δΘ : ControlSeq T P) (t : Fin (T + 1)) :
    ⟪ocAdjoint gradLoss du t, ocRolloutFDeriv dθ₀ du dθ t δΘ⟫_ℝ =
      ⟪ocAdjoint gradLoss du 0, dθ₀ (δΘ 0)⟫_ℝ +
        ∑ s : Fin T with s.succ ≤ t, ⟪ocAdjoint gradLoss du s.succ, dθ s (δΘ s.succ)⟫_ℝ := by
  induction t using Fin.induction with
  | zero => simp [Fin.succ_ne_zero]
  | succ t ih =>
    have hstep : ⟪ocAdjoint gradLoss du t.succ, ocRolloutFDeriv dθ₀ du dθ t.succ δΘ⟫_ℝ =
        ⟪ocAdjoint gradLoss du t.castSucc, ocRolloutFDeriv dθ₀ du dθ t.castSucc δΘ⟫_ℝ +
          ⟪ocAdjoint gradLoss du t.succ, dθ t (δΘ t.succ)⟫_ℝ := by
      rw [ocRolloutFDeriv_succ, ocAdjoint_castSucc]
      simp [inner_add_right, ContinuousLinearMap.adjoint_inner_left]
    have hfilter : Finset.filter (fun s : Fin T ↦ s.succ ≤ t.succ) Finset.univ =
        insert t (Finset.filter (fun s : Fin T ↦ s.succ ≤ t.castSucc) Finset.univ) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hs ↦ (eq_or_lt_of_le hs).imp (fun h ↦ Fin.succ_injective _ h) Nat.lt_succ_iff.mp,
        fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) (fun hs ↦ le_trans hs (Fin.castSucc_le_succ t))⟩
    have hnotmem : t ∉ Finset.filter (fun s : Fin T ↦ s.succ ≤ t.castSucc) Finset.univ := by simp
    rw [hstep, ih, hfilter, Finset.sum_insert hnotmem]; ring

variable {T : ℕ} {ℓ : H → ℝ} {g₀ : P → H} {g : H → P → H}
  {Θ : ControlSeq T P} {gradLoss : H}
  {dθ₀ : P →L[ℝ] H} {du : Fin T → (H →L[ℝ] H)} {dθ : Fin T → (P →L[ℝ] H)}

/-- Fréchet derivative of the rollout terminal loss `Θ' ↦ ℓ (ocRollout g₀ g Θ' (Fin.last T))`
at `Θ`, coinciding with `ocLagrangianFDeriv`. -/
theorem hasFDerivAt_loss_ocRollout
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0))
    (hg : ∀ s : Fin T,
      HasFDerivAt (fun p : H × P ↦ g p.1 p.2) ((du s).coprod (dθ s))
        (ocRollout g₀ g Θ s.castSucc, Θ s.succ)) :
    HasFDerivAt (fun Θ' ↦ ℓ (ocRollout g₀ g Θ' (Fin.last T)))
      (ocLagrangianFDeriv dθ₀ dθ (ocAdjoint gradLoss du)) Θ := by
  have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hℓ).comp Θ
    (hasFDerivAt_ocRollout hg₀ hg (Fin.last T))
  have hdEq : ocLagrangianFDeriv dθ₀ dθ (ocAdjoint gradLoss du) =
      (InnerProductSpace.toDual ℝ H gradLoss).comp (ocRolloutFDeriv dθ₀ du dθ (Fin.last T)) := by
    ext δΘ
    have htel := inner_ocAdjoint_ocRolloutFDeriv gradLoss dθ₀ du dθ δΘ (Fin.last T)
    rw [Finset.filter_true_of_mem fun s _ ↦ Fin.le_last s.succ, ocAdjoint_last,
      inner_neg_left] at htel
    rw [ocLagrangianFDeriv_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply]
    linarith
  rw [hdEq]; exact hcomp

/-- Full control-sequence Fréchet derivative equivalence between the Lagrangian (with states and
multipliers fixed along the forward rollout and backward adjoint) and the rollout terminal loss. -/
theorem hasFDerivAt_ocLagrangian_eq_hasFDerivAt_loss_ocRollout
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0))
    (hg : ∀ s : Fin T,
      HasFDerivAt (fun p : H × P ↦ g p.1 p.2) ((du s).coprod (dθ s))
        (ocRollout g₀ g Θ s.castSucc, Θ s.succ)) :
    fderiv ℝ (fun Θ' ↦ ocLagrangian ℓ g₀ g (ocRollout g₀ g Θ) Θ' (ocAdjoint gradLoss du)) Θ =
      fderiv ℝ (fun Θ' ↦ ℓ (ocRollout g₀ g Θ' (Fin.last T))) Θ := by
  rw [(hasFDerivAt_ocLagrangian ℓ (ocRollout g₀ g Θ) Θ (ocAdjoint gradLoss du) hg₀
        fun s ↦ hasFDerivAt_snd_of_coprod (hg s)).fderiv,
      (hasFDerivAt_loss_ocRollout hℓ hg₀ hg).fderiv]

end FullControlEquivalence

section FullControlGradient

variable {H P : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Explicit Hilbert-space gradient of the Lagrangian and rollout loss with respect to `Θ`. -/
noncomputable def ocControlGrad {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) : ControlSeq T P :=
  WithLp.toLp 2 (Fin.cases (-(dθ₀.adjoint (Λ 0))) (fun s ↦ -((dθ s).adjoint (Λ s.succ))))

/-- Definitional equation for `ocControlGrad`. -/
theorem ocControlGrad_def {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) :
    ocControlGrad dθ₀ dθ Λ = WithLp.toLp 2
      (Fin.cases (-(dθ₀.adjoint (Λ 0))) (fun s ↦ -((dθ s).adjoint (Λ s.succ)))) := by rfl

/-- Initial coordinate of `ocControlGrad`. -/
@[simp]
theorem ocControlGrad_zero {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) : ocControlGrad dθ₀ dθ Λ 0 = -(dθ₀.adjoint (Λ 0)) := by
  simp [ocControlGrad_def]

/-- Successor coordinate of `ocControlGrad`. -/
@[simp]
theorem ocControlGrad_succ {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) (s : Fin T) :
    ocControlGrad dθ₀ dθ Λ s.succ = -((dθ s).adjoint (Λ s.succ)) := by simp [ocControlGrad_def]

private theorem toDual_ocControlGrad {T : ℕ} (dθ₀ : P →L[ℝ] H) (dθ : Fin T → (P →L[ℝ] H))
    (Λ : Fin (T + 1) → H) :
    InnerProductSpace.toDual ℝ (ControlSeq T P) (ocControlGrad dθ₀ dθ Λ) =
      ocLagrangianFDeriv dθ₀ dθ Λ := by
  ext δΘ
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_succ,
    ocLagrangianFDeriv_apply]
  simp only [ocControlGrad_zero, ocControlGrad_succ, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, Finset.sum_neg_distrib]
  ring

variable {T : ℕ} {ℓ : H → ℝ} {g₀ : P → H} {g : H → P → H}
  {Θ : ControlSeq T P} {gradLoss : H}
  {dθ₀ : P →L[ℝ] H} {du : Fin T → (H →L[ℝ] H)} {dθ : Fin T → (P →L[ℝ] H)}

/-- Explicit Hilbert-space gradient of the Lagrangian with respect to the full control sequence. -/
theorem hasGradientAt_ocLagrangian (ℓ : H → ℝ) (U : Fin (T + 1) → H) (Θ : ControlSeq T P)
    (Λ : Fin (T + 1) → H) (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0))
    (hdθ : ∀ s : Fin T, HasFDerivAt (fun v ↦ g (U s.castSucc) v) (dθ s) (Θ s.succ)) :
    HasGradientAt (fun Θ' ↦ ocLagrangian ℓ g₀ g U Θ' Λ) (ocControlGrad dθ₀ dθ Λ) Θ := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_ocControlGrad]
  exact hasFDerivAt_ocLagrangian ℓ U Θ Λ hg₀ hdθ

/-- Explicit Hilbert-space gradient of the rollout terminal loss with respect to `Θ`. -/
theorem hasGradientAt_loss_ocRollout
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0))
    (hg : ∀ s : Fin T,
      HasFDerivAt (fun p : H × P ↦ g p.1 p.2) ((du s).coprod (dθ s))
        (ocRollout g₀ g Θ s.castSucc, Θ s.succ)) :
    HasGradientAt (fun Θ' ↦ ℓ (ocRollout g₀ g Θ' (Fin.last T)))
      (ocControlGrad dθ₀ dθ (ocAdjoint gradLoss du)) Θ := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_ocControlGrad]
  exact hasFDerivAt_loss_ocRollout hℓ hg₀ hg

/-- Full control-sequence gradient equivalence between the Lagrangian (evaluated at the forward
rollout state and backward adjoint multiplier) and the rollout terminal loss. -/
theorem gradient_ocLagrangian_eq_gradient_loss_ocRollout
    (hℓ : HasGradientAt ℓ gradLoss (ocRollout g₀ g Θ (Fin.last T)))
    (hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0))
    (hg : ∀ s : Fin T,
      HasFDerivAt (fun p : H × P ↦ g p.1 p.2) ((du s).coprod (dθ s))
        (ocRollout g₀ g Θ s.castSucc, Θ s.succ)) :
    gradient (fun Θ' ↦ ocLagrangian ℓ g₀ g (ocRollout g₀ g Θ) Θ' (ocAdjoint gradLoss du)) Θ =
      gradient (fun Θ' ↦ ℓ (ocRollout g₀ g Θ' (Fin.last T))) Θ := by
  rw [(hasGradientAt_ocLagrangian ℓ (ocRollout g₀ g Θ) Θ (ocAdjoint gradLoss du) hg₀
        fun s ↦ hasFDerivAt_snd_of_coprod (hg s)).gradient,
      (hasGradientAt_loss_ocRollout hℓ hg₀ hg).gradient]

end FullControlGradient

/-! ### Parallel MRI Data-Fidelity Gradient -/

section PMRIDataFidelity

variable {H Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Gradient of `u ↦ (1 / 2) * ‖A u - f‖ ^ 2`, matching the Landweber parallel MRI update. -/
theorem hasGradientAt_half_norm_sq_linear_sub (A : H →L[ℝ] Y) (f : Y) (u : H) :
    HasGradientAt (fun v ↦ (1 / 2 : ℝ) * ‖A v - f‖ ^ 2) (A.adjoint (A u - f)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdEq : InnerProductSpace.toDual ℝ H (A.adjoint (A u - f)) =
      (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (A u - f)).comp A) := by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [hdEq]
  exact (((A.hasFDerivAt (x := u)).sub_const f).norm_sq).const_mul (1 / 2 : ℝ)

/-- Closed-form gradient of `u ↦ (1 / 2) * ‖A u - f‖ ^ 2`. -/
theorem gradient_half_norm_sq_linear_sub (A : H →L[ℝ] Y) (f : Y) (u : H) :
    gradient (fun v ↦ (1 / 2 : ℝ) * ‖A v - f‖ ^ 2) u = A.adjoint (A u - f) :=
  (hasGradientAt_half_norm_sq_linear_sub A f u).gradient

/-- Multi-coil parallel MRI data-fidelity gradient across `c` sensor coils. -/
theorem hasGradientAt_pmriDataFidelity {c : ℕ} (A : H →L[ℝ] Y) (f : Fin c → Y)
    (u : PiLp 2 (fun _ : Fin c ↦ H)) :
    HasGradientAt
      (fun v : PiLp 2 (fun _ : Fin c ↦ H) ↦ (1 / 2 : ℝ) * ∑ i : Fin c, ‖A (v i) - f i‖ ^ 2)
      (WithLp.toLp 2 (fun i : Fin c ↦ A.adjoint (A (u i) - f i))) u := by
  rw [show (fun v : PiLp 2 (fun _ : Fin c ↦ H) ↦
        (1 / 2 : ℝ) * ∑ i : Fin c, ‖A (v i) - f i‖ ^ 2) =
      ∑ i : Fin c, fun v : PiLp 2 (fun _ : Fin c ↦ H) ↦ (1 / 2 : ℝ) * ‖A (v i) - f i‖ ^ 2 from
    funext fun v ↦ by rw [Finset.mul_sum, Finset.sum_apply], hasGradientAt_iff_hasFDerivAt]
  have hdEq : InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : Fin c ↦ H))
        (WithLp.toLp 2 (fun i : Fin c ↦ A.adjoint (A (u i) - f i))) =
      ∑ i : Fin c, (InnerProductSpace.toDual ℝ H (A.adjoint (A (u i) - f i))).comp
        (PiLp.proj 2 (fun _ : Fin c ↦ H) i) := by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  rw [hdEq]
  refine HasFDerivAt.sum fun i _ ↦ ?_
  have hi := hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_half_norm_sq_linear_sub A (f i) (u i))
  exact hi.comp u (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin c ↦ H) i).hasFDerivAt

end PMRIDataFidelity

/-! ### Non-Vacuity Intended-Domain Witness -/

section NonVacuityWitness

/-- Concrete two-phase nonlinear discrete-time optimal control witness verifying that both sides
of `gradient_ocLagrangian_eq_gradient_loss_ocRollout` are nonzero and equal to `(75, 25, 20)`. -/
theorem chapter3_mlm_nonvacuous_witness :
    let g₀ : ℝ → ℝ := fun θ ↦ θ
    let g : ℝ → ℝ → ℝ := fun u θ ↦ u + θ * u ^ 2
    let ℓ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (u - 1) ^ 2
    let Θ : ControlSeq 2 ℝ := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    let U : Fin 3 → ℝ := ocRollout g₀ g Θ
    let du : Fin 2 → (ℝ →L[ℝ] ℝ) :=
      fun s ↦ (1 + 2 * Θ s.succ * U s.castSucc) • ContinuousLinearMap.id ℝ ℝ
    let Λ : Fin 3 → ℝ := ocAdjoint (U (Fin.last 2) - 1) du
    gradient (fun Θ' ↦ ocLagrangian ℓ g₀ g U Θ' Λ) Θ =
        gradient (fun Θ' ↦ ℓ (ocRollout g₀ g Θ' (Fin.last 2))) Θ ∧
      gradient (fun Θ' ↦ ocLagrangian ℓ g₀ g U Θ' Λ) Θ = WithLp.toLp 2 ![75, 25, 20] ∧
      gradient (fun Θ' ↦ ocLagrangian ℓ g₀ g U Θ' Λ) Θ ≠ 0 ∧
      gradient (fun Θ' ↦ ℓ (ocRollout g₀ g Θ' (Fin.last 2))) Θ ≠ 0 := by
  intro g₀ g ℓ Θ U du Λ
  let dθ₀ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let dθ : Fin 2 → (ℝ →L[ℝ] ℝ) := fun s ↦ (U s.castSucc ^ 2) • ContinuousLinearMap.id ℝ ℝ
  have hℓ : HasGradientAt ℓ (U (Fin.last 2) - 1) (U (Fin.last 2)) := by
    simpa [ℓ, Real.norm_eq_abs, sq_abs, ContinuousLinearMap.adjoint_id] using
      hasGradientAt_half_norm_sq_linear_sub (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) (U (Fin.last 2))
  have hg₀ : HasFDerivAt g₀ dθ₀ (Θ 0) := hasFDerivAt_id (Θ 0)
  have hg : ∀ s : Fin 2,
      HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2) ((du s).coprod (dθ s)) (U s.castSucc, Θ s.succ) := by
    intro s
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (U s.castSucc, Θ s.succ) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (U s.castSucc, Θ s.succ) := hasFDerivAt_snd
    have hsum := h1.add (h2.mul (h1.mul h1))
    rw [show ((fun p : ℝ × ℝ ↦ p.1) +
          (fun p : ℝ × ℝ ↦ p.2) * ((fun p : ℝ × ℝ ↦ p.1) * (fun p : ℝ × ℝ ↦ p.1))) =
        fun p : ℝ × ℝ ↦ g p.1 p.2 from funext fun p ↦ by simp [g, sq]] at hsum
    have hdEq : (du s).coprod (dθ s) = ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Θ s.succ • (U s.castSucc • ContinuousLinearMap.fst ℝ ℝ ℝ +
            U s.castSucc • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (U s.castSucc * U s.castSucc) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [du, dθ]; ring
    rw [hdEq]; exact hsum
  have heq := gradient_ocLagrangian_eq_gradient_loss_ocRollout hℓ hg₀ hg
  have hgradL := (hasGradientAt_ocLagrangian ℓ U Θ Λ hg₀
    fun s ↦ hasFDerivAt_snd_of_coprod (hg s)).gradient
  have hU0 : U 0 = 1 := by simp [U, ocRollout_zero, g₀, Θ]
  have hU1 : U (0 : Fin 2).succ = 2 := by
    change ocRollout g₀ g Θ (0 : Fin 2).succ = 2; rw [ocRollout_succ]
    change g (U 0) (Θ 1) = 2; rw [hU0]; simp [g, Θ]; norm_num
  have hU2 : U (Fin.last 2) = 6 := by
    change ocRollout g₀ g Θ (1 : Fin 2).succ = 6; rw [ocRollout_succ]
    change g (U (0 : Fin 2).succ) (Θ 2) = 6; rw [hU1]; simp [g, Θ]; norm_num
  have hΛ2 : Λ (Fin.last 2) = -5 := by
    change ocAdjoint (U (Fin.last 2) - 1) du (Fin.last 2) = -5; rw [ocAdjoint_last, hU2]; norm_num
  have hΛ1 : Λ (0 : Fin 2).succ = -25 := by
    change ocAdjoint (U (Fin.last 2) - 1) du (1 : Fin 2).castSucc = -25; rw [ocAdjoint_castSucc]
    change ((1 + 2 * Θ 2 * U (0 : Fin 2).succ) • ContinuousLinearMap.id ℝ ℝ).adjoint
      (Λ (Fin.last 2)) = -25
    rw [hΛ2, hU1, map_smul, ContinuousLinearMap.adjoint_id]; simp [Θ]; norm_num
  have hΛ0 : Λ 0 = -75 := by
    change ocAdjoint (U (Fin.last 2) - 1) du (0 : Fin 2).castSucc = -75; rw [ocAdjoint_castSucc]
    change ((1 + 2 * Θ 1 * U 0) • ContinuousLinearMap.id ℝ ℝ).adjoint (Λ (0 : Fin 2).succ) = -75
    rw [hΛ1, hU0, map_smul, ContinuousLinearMap.adjoint_id]; simp [Θ]; norm_num
  have hval : ocControlGrad dθ₀ dθ Λ = WithLp.toLp 2 ![75, 25, 20] := by
    ext i; fin_cases i
    · change ocControlGrad dθ₀ dθ Λ 0 = 75
      rw [ocControlGrad_zero]; simp [dθ₀, ContinuousLinearMap.adjoint_id, hΛ0]
    · change ocControlGrad dθ₀ dθ Λ (0 : Fin 2).succ = 25; rw [ocControlGrad_succ]
      change -(((U 0 ^ 2) • ContinuousLinearMap.id ℝ ℝ).adjoint (Λ (0 : Fin 2).succ)) = 25
      rw [hU0, hΛ1, map_smul, ContinuousLinearMap.adjoint_id]; norm_num
    · change ocControlGrad dθ₀ dθ Λ (1 : Fin 2).succ = 20; rw [ocControlGrad_succ]
      change -(((U (0 : Fin 2).succ ^ 2) • ContinuousLinearMap.id ℝ ℝ).adjoint (Λ (Fin.last 2))) =
        20
      rw [hU1, hΛ2, map_smul, ContinuousLinearMap.adjoint_id]; norm_num
  have hne : WithLp.toLp 2 (![75, 25, 20] : Fin 3 → ℝ) ≠ 0 := fun hzero ↦ by
    have h0 := congrArg (fun x : ControlSeq 2 ℝ ↦ x 0) hzero; norm_num at h0
  exact ⟨heq, hgradL.trans hval, by rw [hgradL, hval]; exact hne,
    by rw [← heq, hgradL, hval]; exact hne⟩

end NonVacuityWitness

end Papers.arxiv_2303_01515
