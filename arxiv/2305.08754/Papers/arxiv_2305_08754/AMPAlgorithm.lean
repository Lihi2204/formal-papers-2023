module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2305_08754.ControlledFunctions
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.GaussianControlled

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# General AMP Recursion, State Evolution Equations, and Subspace Projections

This module formalizes the linear observation model, general Approximate Message Passing (AMP)
recursion with Onsager correction scalars, scalar state evolution (SE) recursion, history matrix
identities, column-space and null-space orthogonal projections, concave subadditivity ($0 < r \le
1$), the repaired $\ell^{2+2\alpha}$ projection bound, and an explicit $\mathbb{R}^3$
counterexample from Section I, Section III, Appendix F, and Appendix H of Dang Qua Nguyen and
Taejoon Kim, *"On the Stability of Approximate Message Passing with Independent Measurement
Ensembles"* (`arXiv:2305.08754v4`), proved under standard Lean axioms.

## Main declarations

* `linearObservation`, `partialDerivVec`, `ampH`, `ampQ`, `ampLambda`, `ampB`, `ampM`, `ampXi`,
  `ampVecU`, `ampVecV`: linear observation model, first-argument partial derivatives, general AMP
  iterates, Onsager scalars, and stacked history row vectors $\mathbf{u}_i^t$, $\mathbf{v}_j^t$.
* `seSigmaSq`, `seSigma`, `seTauSq`, `seTau`, `seTauSq_eq_iterated_integral`,
  `seSigmaSq_succ_eq_iterated_integral`: scalar SE recursion and Fubini integral formulas.
* `ampMatQ`, `ampMatY`, `ampMatM`, `ampMatX`, `mul_ampMatQ`, `transpose_mul_ampMatM`,
  `transpose_ampMatM_mul_ampMatY`, `gramMatrix`, `projCoeffs`, `projPar`, `projPerp`: AMP history
  matrix constraint identities and orthogonal column-space / null-space projections.
* `rpow_abs_add_le_add_rpow_abs_of_le_one`, `integral_rpow_abs_add_le_of_le_one`,
  `vecLpSum_projPerp_le`, `vecLpSum_projPerp_three_counterexample`,
  `not_forall_vecLpSum_projPerp_le_self`: concave power subadditivity ($0 < r \le 1$), repaired
  $\ell^p$ projection bound, and explicit $\mathbb{R}^3$ counterexample at $\alpha = 3/2$.

## Source correspondence

* Section I (`Intro.tex` line 22) and Section III (`MainResult.tex` lines 9–23,
  218) ↔ `linearObservation`, `partialDerivVec`, `ampH`, `ampQ`, `ampLambda`,
  `ampB`, `ampM`, `ampXi`, `ampVecU`, `ampVecV`.
* Section III.C (`MainResult.tex` lines 123–127) ↔ `seSigmaSq`, `seSigma`,
  `seTauSq`, `seTau`, `seTauSq_nonneg`, `seSigmaSq_nonneg`, `sq_seTau`, `sq_seSigma`,
  `integrable_sq_scale_gaussianReal_prod`, `seTauSq_eq_iterated_integral`,
  `seSigmaSq_succ_eq_iterated_integral`.
* Section III.C (`MainResult.tex` lines 132–153) and Appendix H (`Appendix.tex` lines 171–210) ↔
  `ampMatQ`, `ampMatY`,
  `ampMatM`, `ampMatX`, `mul_ampMatQ`, `transpose_mul_ampMatM`, `transpose_ampMatM_mul_ampMatY`,
  `gramMatrix`, `projCoeffs`, `projCoeffs_eq_gramMatrix_inv`, `projPar`, `projPerp`,
  `vecInner_col_projPerp_eq_zero`, `vecInner_projPar_projPerp_eq_zero`, `vecInner_projPar_self`,
  `vecInner_self_eq_projPar_add_projPerp`, `vecInner_projPerp_self_le`.
* Appendix F (`Appendix.tex` line 54) and Appendix H (`Appendix.tex` lines 134–140,
  345–348) ↔ `rpow_abs_add_le_add_rpow_abs_of_le_one`, `integral_rpow_abs_add_le_of_le_one`,
  `vecLpSum_projPerp_le`, `vecLpSum_projPerp_three_counterexample`,
  `not_forall_vecLpSum_projPerp_le_self`.

## Formalization notes

* In Appendix H, Step 3b (`Appendix.tex` line 136) and Step 4b (`Appendix.tex` line 347), the
  proof writes $\sum_{i=1}^N |q_{\perp i}^t|^{2+2\alpha} < \sum_{i=1}^N |q_i^t|^{2+2\alpha}$ (and
  similarly for $\mathbf{m}_\perp^t$) for $\alpha > 1$. Orthogonal projection contracts $\ell^2$
  (`vecInner_projPerp_self_le`) but need not contract $\ell^p$ for $p = 2 + 2\alpha > 2$: at
  $m = 3$, $t = 1$, $\alpha = 3/2$ ($2 + 2\alpha = 5$), $\mathbf{H} = (1, 1, 1)^{\mathsf{T}}$, and
  $\mathbf{u} = (1, 1, -1)^{\mathsf{T}}$, $\mathbf{H}^{\mathsf{T}}\mathbf{H} = [3]$ is invertible
  while $\|\mathbf{u}\|_5^5 = 3 < 1088/243 = \|\mathbf{u}_\perp\|_5^5$
  (`vecLpSum_projPerp_three_counterexample`, `not_forall_vecLpSum_projPerp_le_self`). We prove
  `vecLpSum_projPerp_le`, bounding $\|\mathbf{u}_\perp\|_p^p$ via $\|\mathbf{u}\|_p^p$ and column
  power sums.
-/

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal

/-! ### Part A: Linear Observation Model and General AMP Recursion -/

@[expose] public section

/-- Linear measurement vector $\mathbf{y} = \mathbf{A}\mathbf{x}_0 + \mathbf{w}$. -/
def linearObservation {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) (x₀ : Fin N → ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ := A.mulVec x₀ + w
/-- Defining formula for `linearObservation`. -/
theorem linearObservation_def {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) (x₀ : Fin N → ℝ)
    (w : Fin n → ℝ) : linearObservation A x₀ w = A.mulVec x₀ + w := rfl
/-- Coordinatewise evaluation of `linearObservation`. -/
@[simp, grind =] theorem linearObservation_apply {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    (x₀ : Fin N → ℝ) (w : Fin n → ℝ) (i : Fin n) :
    linearObservation A x₀ w i = A.mulVec x₀ i + w i := rfl

/-- Entrywise partial derivative of `φ` with respect to its first argument at `(u i, v i)`. -/
noncomputable def partialDerivVec {m : ℕ} (φ : ℝ → ℝ → ℝ) (u v : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ deriv (fun z ↦ φ z (v i)) (u i)
/-- Defining formula for `partialDerivVec`. -/
theorem partialDerivVec_def {m : ℕ} (φ : ℝ → ℝ → ℝ) (u v : Fin m → ℝ) :
    partialDerivVec φ u v = fun i ↦ deriv (fun z ↦ φ z (v i)) (u i) := rfl
/-- Coordinatewise evaluation of `partialDerivVec`. -/
@[simp, grind =] theorem partialDerivVec_apply {m : ℕ} (φ : ℝ → ℝ → ℝ) (u v : Fin m → ℝ)
    (i : Fin m) : partialDerivVec φ u v i = deriv (fun z ↦ φ z (v i)) (u i) := rfl
end

section
variable {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ) (q₀ x₀ : Fin N → ℝ)
  (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ)

public section
/-- Auxiliary joint recursion computing `(h^t, q^t, λ_t, b^t)` at AMP step `t : ℕ`. -/
private noncomputable def ampIterAux : ℕ → (Fin N → ℝ) × (Fin N → ℝ) × ℝ × (Fin n → ℝ)
  | 0 => (0, q₀, 0, A.mulVec q₀)
  | t + 1 =>
    let prev := ampIterAux t
    let m_t : Fin n → ℝ := fun i ↦ g t (prev.2.2.2 i) (w i)
    let xi_t : ℝ := vecMean (partialDerivVec (g t) prev.2.2.2 w)
    let h_next : Fin N → ℝ := Aᵀ.mulVec m_t - xi_t • prev.2.1
    let q_next : Fin N → ℝ := fun j ↦ f (t + 1) (h_next j) (x₀ j)
    let lam_next : ℝ := ρ⁻¹ * vecMean (partialDerivVec (f (t + 1)) h_next x₀)
    (h_next, q_next, lam_next, A.mulVec q_next - lam_next • m_t)

/-- Signal-domain AMP iterate $\mathbf{h}^t \in \mathbb{R}^N$ at step `t`. -/
noncomputable def ampH (t : ℕ) : Fin N → ℝ := (ampIterAux ρ A q₀ x₀ w f g t).1
/-- Denoised signal-domain AMP iterate $\mathbf{q}^t \in \mathbb{R}^N$ at step `t`. -/
noncomputable def ampQ (t : ℕ) : Fin N → ℝ := (ampIterAux ρ A q₀ x₀ w f g t).2.1
/-- Signal-domain Onsager scalar $\lambda_t = \rho^{-1} \langle f_t'(\mathbf{h}^t, \mathbf{x}_0)
\rangle$ at step `t` (with $\lambda_0 = 0$). -/
noncomputable def ampLambda (t : ℕ) : ℝ := (ampIterAux ρ A q₀ x₀ w f g t).2.2.1
/-- Measurement-domain AMP iterate $\mathbf{b}^t \in \mathbb{R}^n$ at step `t`. -/
noncomputable def ampB (t : ℕ) : Fin n → ℝ := (ampIterAux ρ A q₀ x₀ w f g t).2.2.2
end

@[expose] public section
/-- Measurement-domain residual AMP iterate $\mathbf{m}^t = g_t(\mathbf{b}^t, \mathbf{w})$. -/
noncomputable def ampM (t : ℕ) : Fin n → ℝ := fun i ↦ g t (ampB ρ A q₀ x₀ w f g t i) (w i)
/-- Measurement-domain Onsager scalar $\xi_t = \langle g_t'(\mathbf{b}^t, \mathbf{w}) \rangle$. -/
noncomputable def ampXi (t : ℕ) : ℝ := vecMean (partialDerivVec (g t) (ampB ρ A q₀ x₀ w f g t) w)

/-- Initial condition $\mathbf{h}^0 = \mathbf{0}_N$ of `ampH`. -/
@[simp, grind =] theorem ampH_zero : ampH ρ A q₀ x₀ w f g 0 = 0 := by rfl
/-- Initial condition $\mathbf{q}^0 = \mathbf{q}_0$ of `ampQ`. -/
@[simp, grind =] theorem ampQ_zero : ampQ ρ A q₀ x₀ w f g 0 = q₀ := by rfl
/-- Initial Onsager scalar $\lambda_0 = 0$ corresponding to $\mathbf{m}^{-1} = \mathbf{0}_n$. -/
@[simp, grind =] theorem ampLambda_zero : ampLambda ρ A q₀ x₀ w f g 0 = 0 := by rfl
/-- Initial measurement iterate $\mathbf{b}^0 = \mathbf{A}\mathbf{q}_0$ of `ampB`. -/
@[simp, grind =] theorem ampB_zero : ampB ρ A q₀ x₀ w f g 0 = A.mulVec q₀ := by rfl

/-- Defining formula $\mathbf{m}^t = g_t(\mathbf{b}^t, \mathbf{w})$ for `ampM` at step `t`. -/
theorem ampM_def (t : ℕ) :
    ampM ρ A q₀ x₀ w f g t = fun i ↦ g t (ampB ρ A q₀ x₀ w f g t i) (w i) := rfl
/-- Coordinatewise evaluation of `ampM` at step `t`. -/
@[simp, grind =] theorem ampM_apply (t : ℕ) (i : Fin n) :
    ampM ρ A q₀ x₀ w f g t i = g t (ampB ρ A q₀ x₀ w f g t i) (w i) := rfl
/-- Defining formula $\xi_t = \langle g_t'(\mathbf{b}^t, \mathbf{w}) \rangle$ for `ampXi`. -/
theorem ampXi_def (t : ℕ) :
    ampXi ρ A q₀ x₀ w f g t = vecMean (partialDerivVec (g t) (ampB ρ A q₀ x₀ w f g t) w) := rfl

/-- Step equation $\mathbf{h}^{t+1} = \mathbf{A}^{\mathsf{T}}\mathbf{m}^t - \xi_t\mathbf{q}^t$. -/
@[simp, grind =] theorem ampH_succ (t : ℕ) :
    ampH ρ A q₀ x₀ w f g (t + 1) =
      Aᵀ.mulVec (ampM ρ A q₀ x₀ w f g t) - ampXi ρ A q₀ x₀ w f g t • ampQ ρ A q₀ x₀ w f g t := by
  rfl
/-- Step equation $\mathbf{q}^{t+1} = f_{t+1}(\mathbf{h}^{t+1}, \mathbf{x}_0)$ for `ampQ`. -/
@[simp, grind =] theorem ampQ_succ (t : ℕ) :
    ampQ ρ A q₀ x₀ w f g (t + 1) =
      fun j ↦ f (t + 1) (ampH ρ A q₀ x₀ w f g (t + 1) j) (x₀ j) := by rfl
/-- Step equation $\lambda_{t+1} = \rho^{-1} \langle f_{t+1}'(\mathbf{h}^{t+1}, \mathbf{x}_0)
\rangle$ for `ampLambda`. -/
@[simp, grind =] theorem ampLambda_succ (t : ℕ) :
    ampLambda ρ A q₀ x₀ w f g (t + 1) =
      ρ⁻¹ * vecMean (partialDerivVec (f (t + 1)) (ampH ρ A q₀ x₀ w f g (t + 1)) x₀) := by rfl
/-- Step equation $\mathbf{b}^{t+1} = \mathbf{A}\mathbf{q}^{t+1} - \lambda_{t+1} \mathbf{m}^t$. -/
@[simp, grind =] theorem ampB_succ (t : ℕ) :
    ampB ρ A q₀ x₀ w f g (t + 1) =
      A.mulVec (ampQ ρ A q₀ x₀ w f g (t + 1)) -
        ampLambda ρ A q₀ x₀ w f g (t + 1) • ampM ρ A q₀ x₀ w f g t := by rfl

/-- Stacked measurement history row vector $\mathbf{u}_i^t = (b_i^0, \dots, b_i^t, w_i)$. -/
noncomputable def ampVecU (t : ℕ) (i : Fin n) : Fin (t + 2) → ℝ :=
  Fin.snoc (fun s : Fin (t + 1) ↦ ampB ρ A q₀ x₀ w f g s.val i) (w i)
/-- Defining formula for `ampVecU`. -/
theorem ampVecU_def (t : ℕ) (i : Fin n) :
    ampVecU ρ A q₀ x₀ w f g t i =
      Fin.snoc (fun s : Fin (t + 1) ↦ ampB ρ A q₀ x₀ w f g s.val i) (w i) := rfl
/-- First `t + 1` coordinates of `ampVecU` give $b_i^s$ for `s : Fin (t + 1)`. -/
@[simp, grind =] theorem ampVecU_castSucc (t : ℕ) (i : Fin n) (s : Fin (t + 1)) :
    ampVecU ρ A q₀ x₀ w f g t i s.castSucc = ampB ρ A q₀ x₀ w f g s.val i := by simp [ampVecU]
/-- Last coordinate of `ampVecU` gives the noise entry $w_i$. -/
@[simp, grind =] theorem ampVecU_last (t : ℕ) (i : Fin n) :
    ampVecU ρ A q₀ x₀ w f g t i (Fin.last (t + 1)) = w i := by simp [ampVecU]

/-- Stacked signal history row vector $\mathbf{v}_j^t = (h_j^1, \dots, h_j^{t+1}, x_{0j})$. -/
noncomputable def ampVecV (t : ℕ) (j : Fin N) : Fin (t + 2) → ℝ :=
  Fin.snoc (fun s : Fin (t + 1) ↦ ampH ρ A q₀ x₀ w f g (s.val + 1) j) (x₀ j)
/-- Defining formula for `ampVecV`. -/
theorem ampVecV_def (t : ℕ) (j : Fin N) :
    ampVecV ρ A q₀ x₀ w f g t j =
      Fin.snoc (fun s : Fin (t + 1) ↦ ampH ρ A q₀ x₀ w f g (s.val + 1) j) (x₀ j) := rfl
/-- First `t + 1` coordinates of `ampVecV` give $h_j^{s+1}$ for `s : Fin (t + 1)`. -/
@[simp, grind =] theorem ampVecV_castSucc (t : ℕ) (j : Fin N) (s : Fin (t + 1)) :
    ampVecV ρ A q₀ x₀ w f g t j s.castSucc = ampH ρ A q₀ x₀ w f g (s.val + 1) j := by
  simp [ampVecV]
/-- Last coordinate of `ampVecV` gives the signal entry $x_{0j}$. -/
@[simp, grind =] theorem ampVecV_last (t : ℕ) (j : Fin N) :
    ampVecV ρ A q₀ x₀ w f g t j (Fin.last (t + 1)) = x₀ j := by simp [ampVecV]

end
end

/-! ### Part B: Scalar State Evolution Recursion -/

section
variable (σ₀ ρ : ℝ) (μ_X0 μ_W : Measure ℝ) (f g : ℕ → ℝ → ℝ → ℝ)

public section

/-- Auxiliary scalar state evolution recursion computing $(\sigma_t^2, \sigma_t)$ at step `t`. -/
private noncomputable def seIterAux : ℕ → ℝ × ℝ
  | 0 => (σ₀ ^ 2, σ₀)
  | t + 1 =>
    let σ_t := (seIterAux t).2
    let τ_t : ℝ :=
      Real.sqrt (∫ p : ℝ × ℝ, (g t (σ_t * p.1) p.2) ^ 2 ∂((gaussianReal 0 1).prod μ_W))
    let σSq_next : ℝ :=
      (∫ p : ℝ × ℝ, (f (t + 1) (τ_t * p.1) p.2) ^ 2 ∂((gaussianReal 0 1).prod μ_X0)) / ρ
    (σSq_next, Real.sqrt σSq_next)

/-- Scalar state evolution variance $\sigma_t^2$ at step `t`. -/
noncomputable def seSigmaSq (t : ℕ) : ℝ := (seIterAux σ₀ ρ μ_X0 μ_W f g t).1
/-- Scalar state evolution standard deviation $\sigma_t$ at step `t`. -/
noncomputable def seSigma (t : ℕ) : ℝ := (seIterAux σ₀ ρ μ_X0 μ_W f g t).2

end

@[expose] public section

/-- Scalar state evolution variance $\tau_t^2 = \mathbb{E}[g_t^2(\sigma_t Z, W)]$ at step `t`. -/
noncomputable def seTauSq (t : ℕ) : ℝ :=
  ∫ p : ℝ × ℝ, (g t (seSigma σ₀ ρ μ_X0 μ_W f g t * p.1) p.2) ^ 2 ∂((gaussianReal 0 1).prod μ_W)
/-- Scalar state evolution standard deviation $\tau_t = \sqrt{\tau_t^2}$ at step `t`. -/
noncomputable def seTau (t : ℕ) : ℝ := Real.sqrt (seTauSq σ₀ ρ μ_X0 μ_W f g t)

/-- Base equation $\sigma_0^2 = \sigma_0^2$ for `seSigmaSq`. -/
@[simp, grind =] theorem seSigmaSq_zero : seSigmaSq σ₀ ρ μ_X0 μ_W f g 0 = σ₀ ^ 2 := by rfl
/-- Base equation $\sigma_0 = \sigma_0$ for `seSigma`. -/
@[simp, grind =] theorem seSigma_zero : seSigma σ₀ ρ μ_X0 μ_W f g 0 = σ₀ := by rfl
/-- Step equation $\sigma_{t+1} = \sqrt{\sigma_{t+1}^2}$ for `seSigma`. -/
@[simp, grind =] theorem seSigma_succ (t : ℕ) :
    seSigma σ₀ ρ μ_X0 μ_W f g (t + 1) = Real.sqrt (seSigmaSq σ₀ ρ μ_X0 μ_W f g (t + 1)) := by rfl
/-- Defining formula $\tau_t^2 = \mathbb{E}[g_t^2(\sigma_t Z, W)]$ for `seTauSq`. -/
theorem seTauSq_def (t : ℕ) :
    seTauSq σ₀ ρ μ_X0 μ_W f g t =
      ∫ p : ℝ × ℝ, (g t (seSigma σ₀ ρ μ_X0 μ_W f g t * p.1) p.2) ^ 2
        ∂((gaussianReal 0 1).prod μ_W) := rfl
/-- Defining formula $\tau_t = \sqrt{\tau_t^2}$ for `seTau`. -/
theorem seTau_def (t : ℕ) :
    seTau σ₀ ρ μ_X0 μ_W f g t = Real.sqrt (seTauSq σ₀ ρ μ_X0 μ_W f g t) := rfl
/-- Step equation $\sigma_{t+1}^2 = \mathbb{E}[f_{t+1}^2(\tau_t Z, X_0)] / \rho$. -/
@[simp, grind =] theorem seSigmaSq_succ (t : ℕ) :
    seSigmaSq σ₀ ρ μ_X0 μ_W f g (t + 1) =
      (∫ p : ℝ × ℝ, (f (t + 1) (seTau σ₀ ρ μ_X0 μ_W f g t * p.1) p.2) ^ 2
        ∂((gaussianReal 0 1).prod μ_X0)) / ρ := by rfl

/-- Nonnegativity of the state evolution variance `seTauSq` at every step `t`. -/
theorem seTauSq_nonneg (t : ℕ) : 0 ≤ seTauSq σ₀ ρ μ_X0 μ_W f g t :=
  integral_nonneg fun p ↦ sq_nonneg (g t (seSigma σ₀ ρ μ_X0 μ_W f g t * p.1) p.2)
/-- Nonnegativity of the state evolution standard deviation `seTau` at every step `t`. -/
theorem seTau_nonneg (t : ℕ) : 0 ≤ seTau σ₀ ρ μ_X0 μ_W f g t := Real.sqrt_nonneg _
/-- Exact square identity `(seTau ... t) ^ 2 = seTauSq ... t` for all `t : ℕ`. -/
theorem sq_seTau (t : ℕ) : (seTau σ₀ ρ μ_X0 μ_W f g t) ^ 2 = seTauSq σ₀ ρ μ_X0 μ_W f g t :=
  Real.sq_sqrt (seTauSq_nonneg σ₀ ρ μ_X0 μ_W f g t)
end
end

@[expose] public section
/-- For `0 < ρ`, the state evolution variance `seSigmaSq` is nonnegative at every step `t`. -/
theorem seSigmaSq_nonneg (σ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (μ_X0 μ_W : Measure ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ) : 0 ≤ seSigmaSq σ₀ ρ μ_X0 μ_W f g t := by
  cases t with
  | zero => rw [seSigmaSq_zero]; exact sq_nonneg σ₀
  | succ k => rw [seSigmaSq_succ]; exact div_nonneg (integral_nonneg fun p ↦ sq_nonneg _) hρ.le

/-- When `0 ≤ σ₀`, `seSigma` equals `Real.sqrt (seSigmaSq ...)` for every `t : ℕ`. -/
theorem seSigma_eq_sqrt {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (ρ : ℝ) (μ_X0 μ_W : Measure ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ) :
    seSigma σ₀ ρ μ_X0 μ_W f g t = Real.sqrt (seSigmaSq σ₀ ρ μ_X0 μ_W f g t) := by
  cases t with
  | zero => simp [Real.sqrt_sq hσ₀]
  | succ k => rfl

/-- For `0 < ρ`, `(seSigma ... t) ^ 2 = seSigmaSq ... t` for all `t : ℕ`. -/
theorem sq_seSigma (σ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (μ_X0 μ_W : Measure ℝ) (f g : ℕ → ℝ → ℝ → ℝ)
    (t : ℕ) : (seSigma σ₀ ρ μ_X0 μ_W f g t) ^ 2 = seSigmaSq σ₀ ρ μ_X0 μ_W f g t := by
  cases t with
  | zero => simp
  | succ k => rw [seSigma_succ]; exact Real.sq_sqrt (seSigmaSq_nonneg σ₀ hρ μ_X0 μ_W f g (k + 1))

/-- Any measure `ν : Measure ℝ` integrating every measurable 1D controlled function is finite. -/
private theorem isFiniteMeasure_of_integrable_controlled {ν : Measure ℝ}
    (hν : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) ν) : IsFiniteMeasure ν := by
  have hctrl : IsControlledFunction (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) :=
    ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, one_lt_two, fun x ↦ by
      rw [abs_one, one_mul, one_mul, Real.rpow_one]; exact Real.one_le_exp (vecL2Norm_nonneg x)⟩
  have h := (hν _ hctrl measurable_const).hasFiniteIntegral
  simp only [HasFiniteIntegral, eNorm_one, lintegral_const, one_mul] at h
  exact ⟨h⟩

/-- Joint product integrability of `(z, y) ↦ (h (c * z) y) ^ 2` on `(gaussianReal 0 1).prod ν`
when `(x₀, x₁) ↦ h x₀ x₁` is a measurable controlled function and `ν` integrates 1D controlled
functions. -/
theorem integrable_sq_scale_gaussianReal_prod {h : ℝ → ℝ → ℝ}
    (hctrl : IsControlledFunction (fun x : Fin 2 → ℝ ↦ h (x 0) (x 1)))
    (hmeas : Measurable (fun x : Fin 2 → ℝ ↦ h (x 0) (x 1))) (c : ℝ) {ν : Measure ℝ}
    (hν : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) ν) :
    Integrable (fun p : ℝ × ℝ ↦ (h (c * p.1) p.2) ^ 2) ((gaussianReal 0 1).prod ν) := by
  rcases isControlledFunction_iff_vecLpSum.mp hctrl.sq with ⟨c₁, _, c₂, hc₂, lam, hl1, hl2, hb⟩
  have hint₁ : Integrable
      (fun z : ℝ ↦ c₁ * Real.exp ((c₂ * |c| ^ lam) * |z| ^ lam)) (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_rpow_gaussianReal 0 1 (c₂ * |c| ^ lam) hl1 hl2).const_mul c₁
  let ψ : (Fin 1 → ℝ) → ℝ := fun y ↦ 1 * Real.exp (c₂ * vecLpSum lam y)
  have hint₂ : Integrable (fun w : ℝ ↦ ψ ![w]) ν :=
    hν ψ (isControlledFunction_exp_vecLpSum zero_lt_one hc₂ hl1 hl2)
      (by simp only [ψ, vecLpSum_def]; fun_prop)
  have hpair_cont : Continuous (fun p : ℝ × ℝ ↦ (![c * p.1, p.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_; fin_cases i <;> (dsimp; fun_prop)
  have hmeas_sq : Measurable (fun p : ℝ × ℝ ↦ (h (c * p.1) p.2) ^ 2) := by
    simpa [Function.comp_def] using (hmeas.pow_const 2).comp hpair_cont.measurable
  refine (hint₁.mul_prod hint₂).mono' hmeas_sq.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have hbp := hb ![c * p.1, p.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbp
  refine hbp.trans (le_of_eq ?_)
  have hvec2 : vecLpSum lam (![c * p.1, p.2] : Fin 2 → ℝ) =
      |c| ^ lam * |p.1| ^ lam + vecLpSum lam (![p.2] : Fin 1 → ℝ) := by
    simp [vecLpSum_def, Fin.sum_univ_two, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg p.1)]
  dsimp [ψ]; rw [hvec2, mul_add, ← mul_assoc c₂, Real.exp_add, one_mul, ← mul_assoc]

/-- Fubini iterated-integral representation of `seTauSq` for measurable controlled `g t`. -/
theorem seTauSq_eq_iterated_integral (σ₀ ρ : ℝ) (μ_X0 : Measure ℝ) {μ_W : Measure ℝ}
    (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ)
    (hg_ctrl : IsControlledFunction (fun p : Fin 2 → ℝ ↦ g t (p 0) (p 1)))
    (hg_meas : Measurable (fun p : Fin 2 → ℝ ↦ g t (p 0) (p 1)))
    (hμ_W : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ_W) :
    seTauSq σ₀ ρ μ_X0 μ_W f g t =
      ∫ z : ℝ, (∫ w : ℝ, (g t (seSigma σ₀ ρ μ_X0 μ_W f g t * z) w) ^ 2 ∂μ_W)
        ∂(gaussianReal 0 1) := by
  have : IsFiniteMeasure μ_W := isFiniteMeasure_of_integrable_controlled hμ_W
  exact integral_prod _
    (integrable_sq_scale_gaussianReal_prod hg_ctrl hg_meas (seSigma σ₀ ρ μ_X0 μ_W f g t) hμ_W)

/-- Fubini iterated-integral representation of `seSigmaSq` at `t + 1` for controlled `f`. -/
theorem seSigmaSq_succ_eq_iterated_integral (σ₀ ρ : ℝ) {μ_X0 : Measure ℝ} (μ_W : Measure ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ)
    (hf_ctrl : IsControlledFunction (fun p : Fin 2 → ℝ ↦ f (t + 1) (p 0) (p 1)))
    (hf_meas : Measurable (fun p : Fin 2 → ℝ ↦ f (t + 1) (p 0) (p 1)))
    (hμ_X0 : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun x : ℝ ↦ ψ ![x]) μ_X0) :
    seSigmaSq σ₀ ρ μ_X0 μ_W f g (t + 1) =
      (∫ z : ℝ, (∫ x : ℝ, (f (t + 1) (seTau σ₀ ρ μ_X0 μ_W f g t * z) x) ^ 2 ∂μ_X0)
        ∂(gaussianReal 0 1)) / ρ := by
  have : IsFiniteMeasure μ_X0 := isFiniteMeasure_of_integrable_controlled hμ_X0
  rw [seSigmaSq_succ, integral_prod _
    (integrable_sq_scale_gaussianReal_prod hf_ctrl hf_meas (seTau σ₀ ρ μ_X0 μ_W f g t) hμ_X0)]

/-! ### Part C: History Matrices and Subspace Projections -/

section
variable {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ) (q₀ x₀ : Fin N → ℝ)
  (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ)

/-- Signal history matrix $\mathbf{Q}_t = [\mathbf{q}^0 \mid \dots \mid \mathbf{q}^{t-1}]$. -/
noncomputable def ampMatQ (t : ℕ) : Matrix (Fin N) (Fin t) ℝ :=
  Matrix.of fun j r ↦ ampQ ρ A q₀ x₀ w f g r.val j
/-- Defining formula for `ampMatQ`. -/
theorem ampMatQ_def (t : ℕ) :
    ampMatQ ρ A q₀ x₀ w f g t = Matrix.of fun j r ↦ ampQ ρ A q₀ x₀ w f g r.val j := rfl
/-- Entrywise evaluation of `ampMatQ`. -/
@[simp, grind =] theorem ampMatQ_apply (t : ℕ) (j : Fin N) (r : Fin t) :
    ampMatQ ρ A q₀ x₀ w f g t j r = ampQ ρ A q₀ x₀ w f g r.val j := rfl

/-- Measurement history matrix $\mathbf{Y}_t = [\mathbf{b}^0 \mid \mathbf{b}^1 + \lambda_1
\mathbf{m}^0 \mid \dots \mid \mathbf{b}^{t-1} + \lambda_{t-1} \mathbf{m}^{t-2}]$. -/
noncomputable def ampMatY (t : ℕ) : Matrix (Fin n) (Fin t) ℝ :=
  Matrix.of fun i r ↦
    if r.val = 0 then ampB ρ A q₀ x₀ w f g 0 i
    else ampB ρ A q₀ x₀ w f g r.val i +
      ampLambda ρ A q₀ x₀ w f g r.val * ampM ρ A q₀ x₀ w f g (r.val - 1) i
/-- Defining formula for `ampMatY`. -/
theorem ampMatY_def (t : ℕ) :
    ampMatY ρ A q₀ x₀ w f g t = Matrix.of fun i r ↦
      if r.val = 0 then ampB ρ A q₀ x₀ w f g 0 i
      else ampB ρ A q₀ x₀ w f g r.val i +
        ampLambda ρ A q₀ x₀ w f g r.val * ampM ρ A q₀ x₀ w f g (r.val - 1) i := rfl
/-- Entrywise evaluation of `ampMatY`. -/
@[simp, grind =] theorem ampMatY_apply (t : ℕ) (i : Fin n) (r : Fin t) :
    ampMatY ρ A q₀ x₀ w f g t i r =
      if r.val = 0 then ampB ρ A q₀ x₀ w f g 0 i
      else ampB ρ A q₀ x₀ w f g r.val i +
        ampLambda ρ A q₀ x₀ w f g r.val * ampM ρ A q₀ x₀ w f g (r.val - 1) i := rfl

/-- Residual history matrix $\mathbf{M}_t = [\mathbf{m}^0 \mid \dots \mid \mathbf{m}^{t-1}]$. -/
noncomputable def ampMatM (t : ℕ) : Matrix (Fin n) (Fin t) ℝ :=
  Matrix.of fun i r ↦ ampM ρ A q₀ x₀ w f g r.val i
/-- Defining formula for `ampMatM`. -/
theorem ampMatM_def (t : ℕ) :
    ampMatM ρ A q₀ x₀ w f g t = Matrix.of fun i r ↦ ampM ρ A q₀ x₀ w f g r.val i := rfl
/-- Entrywise evaluation of `ampMatM`. -/
@[simp, grind =] theorem ampMatM_apply (t : ℕ) (i : Fin n) (r : Fin t) :
    ampMatM ρ A q₀ x₀ w f g t i r = ampM ρ A q₀ x₀ w f g r.val i := rfl

/-- Dual signal history matrix $\mathbf{X}_t = [\mathbf{h}^1 + \xi_0 \mathbf{q}^0 \mid \dots \mid
\mathbf{h}^t + \xi_{t-1} \mathbf{q}^{t-1}]$. -/
noncomputable def ampMatX (t : ℕ) : Matrix (Fin N) (Fin t) ℝ :=
  Matrix.of fun j r ↦
    ampH ρ A q₀ x₀ w f g (r.val + 1) j +
      ampXi ρ A q₀ x₀ w f g r.val * ampQ ρ A q₀ x₀ w f g r.val j
/-- Defining formula for `ampMatX`. -/
theorem ampMatX_def (t : ℕ) :
    ampMatX ρ A q₀ x₀ w f g t = Matrix.of fun j r ↦
      ampH ρ A q₀ x₀ w f g (r.val + 1) j +
        ampXi ρ A q₀ x₀ w f g r.val * ampQ ρ A q₀ x₀ w f g r.val j := rfl
/-- Entrywise evaluation of `ampMatX`. -/
@[simp, grind =] theorem ampMatX_apply (t : ℕ) (j : Fin N) (r : Fin t) :
    ampMatX ρ A q₀ x₀ w f g t j r =
      ampH ρ A q₀ x₀ w f g (r.val + 1) j +
        ampXi ρ A q₀ x₀ w f g r.val * ampQ ρ A q₀ x₀ w f g r.val j := rfl

/-- Linear constraint identity $\mathbf{A}\mathbf{Q}_t = \mathbf{Y}_t$ for history matrices. -/
theorem mul_ampMatQ (t : ℕ) : A * ampMatQ ρ A q₀ x₀ w f g t = ampMatY ρ A q₀ x₀ w f g t := by
  ext i r; rw [Matrix.mul_apply, ampMatY_apply]
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · simp [hr0, Matrix.mulVec, dotProduct]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    simp [hk, Matrix.mulVec, dotProduct]

/-- Adjoint linear constraint identity $\mathbf{A}^{\mathsf{T}}\mathbf{M}_t = \mathbf{X}_t$. -/
theorem transpose_mul_ampMatM (t : ℕ) :
    Aᵀ * ampMatM ρ A q₀ x₀ w f g t = ampMatX ρ A q₀ x₀ w f g t := by
  ext j r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Cross-Gram symmetry identity $\mathbf{M}_t^{\mathsf{T}}\mathbf{Y}_t =
\mathbf{X}_t^{\mathsf{T}}\mathbf{Q}_t$. -/
theorem transpose_ampMatM_mul_ampMatY (t : ℕ) :
    (ampMatM ρ A q₀ x₀ w f g t)ᵀ * ampMatY ρ A q₀ x₀ w f g t =
      (ampMatX ρ A q₀ x₀ w f g t)ᵀ * ampMatQ ρ A q₀ x₀ w f g t := by
  rw [← mul_ampMatQ, ← transpose_mul_ampMatM, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
end

/-- Normalized Gram matrix $\frac{1}{m} \mathbf{H}^{\mathsf{T}}\mathbf{H}$ of `H`. -/
noncomputable def gramMatrix {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) :
    Matrix (Fin t) (Fin t) ℝ := (m : ℝ)⁻¹ • (Hᵀ * H)
/-- Defining formula for `gramMatrix`. -/
theorem gramMatrix_def {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) :
    gramMatrix H = (m : ℝ)⁻¹ • (Hᵀ * H) := rfl
/-- Entry `(r, s)` of `gramMatrix H` equals `vecInner` of columns `r` and `s`. -/
@[simp, grind =] theorem gramMatrix_apply {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (r s : Fin t) :
    gramMatrix H r s = vecInner (fun i ↦ H i r) (fun i ↦ H i s) := by
  simp [gramMatrix, Matrix.mul_apply, vecInner_def]

/-- For `0 < m`, `IsUnit (gramMatrix H).det` is equivalent to `IsUnit (Hᵀ * H).det`. -/
theorem isUnit_gramMatrix_det_iff {m t : ℕ} (hm : 0 < m) (H : Matrix (Fin m) (Fin t) ℝ) :
    IsUnit (gramMatrix H).det ↔ IsUnit (Hᵀ * H).det := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [gramMatrix_def, Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero t (inv_ne_zero hm0))

/-- Least-squares column-space projection coefficients
$(\mathbf{H}^{\mathsf{T}}\mathbf{H})^{-1} \mathbf{H}^{\mathsf{T}}\mathbf{u} \in \mathbb{R}^t$. -/
noncomputable def projCoeffs {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    Fin t → ℝ := ((Hᵀ * H)⁻¹).mulVec (Hᵀ.mulVec u)
/-- Defining formula for `projCoeffs`. -/
theorem projCoeffs_def {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    projCoeffs H u = ((Hᵀ * H)⁻¹).mulVec (Hᵀ.mulVec u) := rfl

/-- Scale-invariant formula for `projCoeffs` via `(gramMatrix H)⁻¹` when `0 < m`. -/
theorem projCoeffs_eq_gramMatrix_inv {m t : ℕ} (hm : 0 < m) (H : Matrix (Fin m) (Fin t) ℝ)
    (u : Fin m → ℝ) :
    projCoeffs H u = ((gramMatrix H)⁻¹).mulVec (fun r ↦ vecInner (fun i ↦ H i r) u) := by
  rcases Nat.eq_zero_or_pos t with rfl | _
  · ext r; exact r.elim0
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hvec : (fun r ↦ vecInner (fun i ↦ H i r) u) = (m : ℝ)⁻¹ • Hᵀ.mulVec u := by
    ext r; simp [vecInner_def, Matrix.mulVec, dotProduct]
  by_cases hH : IsUnit (Hᵀ * H).det
  · have hinv : (gramMatrix H)⁻¹ = (m : ℝ) • (Hᵀ * H)⁻¹ := Matrix.inv_eq_right_inv (by
      rw [gramMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hm0,
        one_smul, Matrix.mul_nonsing_inv _ hH])
    rw [hinv, hvec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hm0,
      one_smul, projCoeffs_def]
  · have hgH : ¬ IsUnit (gramMatrix H).det := mt (isUnit_gramMatrix_det_iff hm H).mp hH
    rw [projCoeffs_def, Matrix.nonsing_inv_apply_not_isUnit _ hH,
      Matrix.nonsing_inv_apply_not_isUnit _ hgH, Matrix.zero_mulVec, Matrix.zero_mulVec]

/-- Column-space projection $\mathbf{u}_\parallel = \sum_{r=0}^{t-1} \beta_r \mathbf{h}_r$. -/
noncomputable def projPar {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ r : Fin t, projCoeffs H u r * H i r
/-- Defining formula for `projPar`. -/
theorem projPar_def {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    projPar H u = fun i ↦ ∑ r : Fin t, projCoeffs H u r * H i r := rfl
/-- Identification of `projPar H u` with `H.mulVec (projCoeffs H u)`. -/
theorem projPar_eq_mulVec {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    projPar H u = H.mulVec (projCoeffs H u) := by
  ext i; simp [projPar, Matrix.mulVec, dotProduct, mul_comm]
/-- When `H` has `0` columns, `projPar H u = 0`. -/
@[simp, grind =] theorem projPar_zero_cols {m : ℕ} (H : Matrix (Fin m) (Fin 0) ℝ)
    (u : Fin m → ℝ) : projPar H u = 0 := by ext i; simp [projPar]

/-- Null-space residual projection $\mathbf{u}_\perp = \mathbf{u} - \mathbf{u}_\parallel$. -/
noncomputable def projPerp {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  u - projPar H u
/-- Defining formula for `projPerp`. -/
theorem projPerp_def {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    projPerp H u = u - projPar H u := rfl
/-- When `H` has `0` columns, `projPerp H u = u`. -/
@[simp, grind =] theorem projPerp_zero_cols {m : ℕ} (H : Matrix (Fin m) (Fin 0) ℝ)
    (u : Fin m → ℝ) : projPerp H u = u := by simp [projPerp]

/-- When `Hᵀ * H` is invertible, every column of `H` is orthogonal to `projPerp H u`. -/
theorem vecInner_col_projPerp_eq_zero {m t : ℕ} {H : Matrix (Fin m) (Fin t) ℝ}
    (hH : IsUnit (Hᵀ * H).det) (u : Fin m → ℝ) (r : Fin t) :
    vecInner (fun i ↦ H i r) (projPerp H u) = 0 := by
  have hmul : Hᵀ.mulVec (projPerp H u) = 0 := by
    rw [projPerp_def, projPar_eq_mulVec, projCoeffs_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH, Matrix.one_mulVec, sub_self]
  have hr : ∑ i : Fin m, H i r * projPerp H u i = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul r
  rw [vecInner_def, hr, mul_zero]

/-- When `Hᵀ * H` is invertible, `projPar H u` and `projPerp H u` are orthogonal. -/
theorem vecInner_projPar_projPerp_eq_zero {m t : ℕ} {H : Matrix (Fin m) (Fin t) ℝ}
    (hH : IsUnit (Hᵀ * H).det) (u : Fin m → ℝ) :
    vecInner (projPar H u) (projPerp H u) = 0 := by
  have hpar : projPar H u = fun i ↦ ∑ r : Fin t, (projCoeffs H u r • fun j ↦ H j r) i := by
    ext i; simp [projPar]
  rw [hpar, vecInner_sum_left]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [vecInner_smul_left, vecInner_col_projPerp_eq_zero hH u r, mul_zero]

/-- Quadratic-form expansion of `vecInner (projPar H u) (projPar H u)` via `projCoeffs H u`. -/
theorem vecInner_projPar_self {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    vecInner (projPar H u) (projPar H u) =
      ∑ r : Fin t, ∑ s : Fin t,
        projCoeffs H u r * projCoeffs H u s * vecInner (fun i ↦ H i r) (fun i ↦ H i s) := by
  have hpar : projPar H u = fun i ↦ ∑ r : Fin t, (projCoeffs H u r • fun j ↦ H j r) i := by
    ext i; simp [projPar]
  rw [hpar, vecInner_sum_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vecInner_smul_left, vecInner_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [vecInner_smul_right, mul_assoc]

/-- Pythagorean decomposition $\langle \mathbf{u}, \mathbf{u} \rangle =
\langle \mathbf{u}_\parallel, \mathbf{u}_\parallel \rangle +
\langle \mathbf{u}_\perp, \mathbf{u}_\perp \rangle$. -/
theorem vecInner_self_eq_projPar_add_projPerp {m t : ℕ} {H : Matrix (Fin m) (Fin t) ℝ}
    (hH : IsUnit (Hᵀ * H).det) (u : Fin m → ℝ) :
    vecInner u u =
      vecInner (projPar H u) (projPar H u) + vecInner (projPerp H u) (projPerp H u) := by
  have hu : u = projPar H u + projPerp H u := by simp [projPerp]
  conv_lhs => rw [hu]
  rw [vecInner_add_left, vecInner_add_right, vecInner_add_right,
    vecInner_projPar_projPerp_eq_zero hH u, vecInner_comm (projPerp H u) (projPar H u),
    vecInner_projPar_projPerp_eq_zero hH u]
  ring

/-- Euclidean contraction $\langle \mathbf{u}_\perp, \mathbf{u}_\perp \rangle \le
\langle \mathbf{u}, \mathbf{u} \rangle$ when `Hᵀ * H` is invertible. -/
theorem vecInner_projPerp_self_le {m t : ℕ} {H : Matrix (Fin m) (Fin t) ℝ}
    (hH : IsUnit (Hᵀ * H).det) (u : Fin m → ℝ) :
    vecInner (projPerp H u) (projPerp H u) ≤ vecInner u u := by
  linarith [vecInner_self_eq_projPar_add_projPerp hH u, vecInner_self_nonneg (projPar H u)]

/-! ### Part D: Concave Subadditivity, Repaired $\ell^p$ Projection Bound, and Counterexample -/

/-- Concave subadditivity: for `0 < r ≤ 1` and `a, b : ℝ`, $|a + b|^r \le |a|^r + |b|^r$. -/
theorem rpow_abs_add_le_add_rpow_abs_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (a b : ℝ) :
    |a + b| ^ r ≤ |a| ^ r + |b| ^ r :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hr0.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg a) (abs_nonneg b) hr0.le hr1)

/-- Integral subadditivity for `0 < r ≤ 1`: $\mathbb{E}[|X + Y|^r] \le \mathbb{E}[|X|^r] +
\mathbb{E}[|Y|^r]$. -/
theorem integral_rpow_abs_add_le_of_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {X Y : Ω → ℝ}
    (hXY : Integrable (fun ω ↦ |X ω + Y ω| ^ r) μ)
    (hX : Integrable (fun ω ↦ |X ω| ^ r) μ) (hY : Integrable (fun ω ↦ |Y ω| ^ r) μ) :
    ∫ ω, |X ω + Y ω| ^ r ∂μ ≤ (∫ ω, |X ω| ^ r ∂μ) + ∫ ω, |Y ω| ^ r ∂μ := by
  rw [← integral_add hX hY]
  exact integral_mono hXY (hX.add hY) fun ω ↦
    rpow_abs_add_le_add_rpow_abs_of_le_one hr0 hr1 (X ω) (Y ω)

/-- Piecewise constant $c_r = 1$ for $r \le 1$ and $c_r = 2^{r-1}$ for $r > 1$ in the power-sum
moment inequality. -/
noncomputable def rpowSumConst (r : ℝ) : ℝ := if r ≤ 1 then 1 else (2 : ℝ) ^ (r - 1)

/-- Defining formula for `rpowSumConst`. -/
theorem rpowSumConst_def (r : ℝ) : rpowSumConst r = if r ≤ 1 then 1 else (2 : ℝ) ^ (r - 1) := rfl

/-- Unified $r$-th absolute-moment sum inequality for `0 < r`:
$\mathbb{E}[|X + Y|^r] \le c_r (\mathbb{E}[|X|^r] + \mathbb{E}[|Y|^r])$. -/
theorem integral_rpow_abs_add_le_rpowSumConst {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr0 : 0 < r) {X Y : Ω → ℝ}
    (hXY : Integrable (fun ω ↦ |X ω + Y ω| ^ r) μ)
    (hX : Integrable (fun ω ↦ |X ω| ^ r) μ) (hY : Integrable (fun ω ↦ |Y ω| ^ r) μ) :
    ∫ ω, |X ω + Y ω| ^ r ∂μ ≤ rpowSumConst r * ((∫ ω, |X ω| ^ r ∂μ) + ∫ ω, |Y ω| ^ r ∂μ) := by
  rw [rpowSumConst_def]
  split_ifs with hr1
  · simpa using integral_rpow_abs_add_le_of_le_one hr0 hr1 hXY hX hY
  · have hr_ge : 1 ≤ r := le_of_not_ge hr1
    simpa [sub_neg_eq_add] using integral_rpow_abs_sub_le hr_ge (Y := fun ω ↦ -Y ω)
      (by simpa [sub_neg_eq_add] using hXY) hX (by simpa using hY)

/-- Specialization of `integral_rpow_abs_add_le_rpowSumConst` to a constant shift `y : ℝ` on a
probability space: $\mathbb{E}[|X + y|^r] \le c_r (\mathbb{E}[|X|^r] + |y|^r)$. -/
theorem integral_rpow_abs_add_const_le_rpowSumConst {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℝ} (hr0 : 0 < r) {X : Ω → ℝ} (y : ℝ)
    (hXy : Integrable (fun ω ↦ |X ω + y| ^ r) μ) (hX : Integrable (fun ω ↦ |X ω| ^ r) μ) :
    ∫ ω, |X ω + y| ^ r ∂μ ≤ rpowSumConst r * ((∫ ω, |X ω| ^ r ∂μ) + |y| ^ r) := by
  simpa using integral_rpow_abs_add_le_rpowSumConst hr0 (Y := fun _ ↦ y) hXy hX (integrable_const _)

/-- Repaired $\ell^p$ bound on `projPerp H u` for `1 ≤ p`: $\|\mathbf{u}_\perp\|_p^p \le
(t + 1)^{p - 1} (\|\mathbf{u}\|_p^p + \sum_{r=0}^{t-1} |\beta_r|^p \|\mathbf{h}_r\|_p^p)$. -/
theorem vecLpSum_projPerp_le {m t : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    vecLpSum p (projPerp H u) ≤
      ((t + 1 : ℕ) : ℝ) ^ (p - 1) *
        (vecLpSum p u + ∑ r : Fin t, |projCoeffs H u r| ^ p * vecLpSum p (fun i ↦ H i r)) := by
  have hcoord : ∀ i : Fin m, |projPerp H u i| ^ p ≤
      ((t + 1 : ℕ) : ℝ) ^ (p - 1) *
        (|u i| ^ p + ∑ r : Fin t, |projCoeffs H u r| ^ p * |H i r| ^ p) := fun i ↦ by
    let v : Fin (t + 1) → ℝ := Fin.snoc (fun r : Fin t ↦ -(projCoeffs H u r * H i r)) (u i)
    have hsum : projPerp H u i = ∑ k : Fin (t + 1), v k := by
      simp [v, projPerp, projPar, Fin.sum_univ_castSucc, sub_eq_add_neg, add_comm]
    have hvsum : vecLpSum p v =
        |u i| ^ p + ∑ r : Fin t, |projCoeffs H u r| ^ p * |H i r| ^ p := by
      rw [vecLpSum_def, Fin.sum_univ_castSucc]
      simp only [v, Fin.snoc_last, Fin.snoc_castSucc, abs_neg, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), add_comm]
    rw [hsum, ← hvsum]
    exact rpow_abs_sum_le_card_rpow_mul_vecLpSum hp v
  calc
    vecLpSum p (projPerp H u) = ∑ i : Fin m, |projPerp H u i| ^ p := rfl
    _ ≤ ∑ i : Fin m, ((t + 1 : ℕ) : ℝ) ^ (p - 1) *
          (|u i| ^ p + ∑ r : Fin t, |projCoeffs H u r| ^ p * |H i r| ^ p) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ((t + 1 : ℕ) : ℝ) ^ (p - 1) *
          (vecLpSum p u + ∑ r : Fin t, |projCoeffs H u r| ^ p * vecLpSum p (fun i ↦ H i r)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; rw [vecLpSum_def]; congr 1
        exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, vecLpSum_def]

/-- Concrete witness in $\mathbb{R}^3$ at `m = 3`, `t = 1`, `α = 3 / 2` (`2 + 2 * α = 5`),
`H = (1, 1, 1)ᵀ`, and `u = (1, 1, -1)ᵀ` with invertible `Hᵀ * H` for which
$\|\mathbf{u}\|_5^5 = 3 < 1088 / 243 = \|\mathbf{u}_\perp\|_5^5$. -/
theorem vecLpSum_projPerp_three_counterexample :
    let H : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let u : Fin 3 → ℝ := ![1, 1, -1]
    IsUnit (Hᵀ * H).det ∧
      vecLpSum (2 + 2 * (3 / 2 : ℝ)) u = 3 ∧
      vecLpSum (2 + 2 * (3 / 2 : ℝ)) (projPerp H u) = 1088 / 243 ∧
      vecLpSum (2 + 2 * (3 / 2 : ℝ)) u < vecLpSum (2 + 2 * (3 / 2 : ℝ)) (projPerp H u) := by
  dsimp only
  let H : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let u : Fin 3 → ℝ := ![1, 1, -1]
  have hHtH : Hᵀ * H = Matrix.of fun _ _ ↦ (3 : ℝ) := by
    ext r s; fin_cases r; fin_cases s; norm_num [H, Matrix.mul_apply, Fin.sum_univ_three]
  have hunit : IsUnit (Hᵀ * H).det := by
    rw [hHtH, Matrix.det_unique, isUnit_iff_ne_zero]; norm_num
  have hinv : (Hᵀ * H)⁻¹ = Matrix.of fun _ _ ↦ (3 : ℝ)⁻¹ := Matrix.inv_eq_right_inv (by
    ext r s; fin_cases r; fin_cases s; norm_num [hHtH, Matrix.mul_apply])
  have hcoeff : projCoeffs H u 0 = 1 / 3 := by
    rw [projCoeffs, hinv]
    simp [H, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hperp : projPerp H u = ![2 / 3, 2 / 3, -4 / 3] := by
    ext i; fin_cases i <;> norm_num [projPerp, projPar, hcoeff, H, u]
  have hexp : (2 + 2 * (3 / 2 : ℝ)) = ((5 : ℕ) : ℝ) := by norm_num
  have hu5 : vecLpSum (2 + 2 * (3 / 2 : ℝ)) u = 3 := by
    rw [vecLpSum_def, hexp]; simp only [Real.rpow_natCast, Fin.sum_univ_three, u]; norm_num
  have hperp5 : vecLpSum (2 + 2 * (3 / 2 : ℝ)) (projPerp H u) = 1088 / 243 := by
    rw [hperp, vecLpSum_def, hexp]; simp only [Real.rpow_natCast, Fin.sum_univ_three]; norm_num
  exact ⟨hunit, hu5, hperp5, by rw [hu5, hperp5]; norm_num⟩

/-- Orthogonal projection `projPerp H u` does not in general contract `vecLpSum (2 + 2 * α)` for
`1 < α`, even when `Hᵀ * H` is invertible. -/
theorem not_forall_vecLpSum_projPerp_le_self :
    ¬ ∀ (m t : ℕ) (α : ℝ), 1 < α → ∀ (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ),
      IsUnit (Hᵀ * H).det →
        vecLpSum (2 + 2 * α) (projPerp H u) ≤ vecLpSum (2 + 2 * α) u := by
  intro h
  rcases vecLpSum_projPerp_three_counterexample with ⟨hunit, _, _, hlt⟩
  exact hlt.not_ge (h 3 1 (3 / 2) (by norm_num) (Matrix.of fun _ _ ↦ 1) ![1, 1, -1] hunit)

end

end Papers.arxiv_2305_08754
