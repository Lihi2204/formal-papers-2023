module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2310_02725.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# General `1:1` Phase-Locked States, Block Jacobian, and Rotational Zero Mode

Existence criteria and exact linearization for general `1:1` phase-locked states of the averaged
$O(\varepsilon^2)$ phase-isostable oscillator network equations in Nicks, Allen, and Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`).

For fixed relative phases $\Phi \in \mathbb{R}^N$ and non-zero coupling strength $\varepsilon$,
the algebraic phase-locking equations rewrite in terms of interaction vectors $p, q$ and matrices
$P, Q$, showing that any phase-locked trajectory with invertible $P$ has time-independent
isostable coordinates and yielding a closed-form existence condition when $Q$ is invertible.
Linearizing the averaged phase-isostable vector field around $(\Phi, \Psi)$ produces the
$2N \times 2N$ block Jacobian $\mathcal{J}$ with $N \times N$ blocks
$\mathcal{H}^{(1)}, \ldots, \mathcal{H}^{(4)}$, whose kernel always contains the uniform
phase-shift mode $(1, \ldots, 1, 0, \ldots, 0)$.

## Main declarations

- `Papers.«arxiv-2310.02725».pVec`, `qVec`, `pMatrix`, `qMatrix`:
  phase-locking interaction vectors $p, q$ and matrices $P, Q$ at relative phases $\Phi$.
- `Papers.«arxiv-2310.02725».isPhaseLockedState_iff_matrix_eq`,
  `isPhaseLockedState_of_isUnit_qMatrix`, `const_iso_of_phaseLocked_of_isUnit_pMatrix`:
  matrix characterization of `IsPhaseLockedState`, explicit existence formula when $Q$ is
  invertible, and constancy of isostable trajectories $\psi(t)$ when $P$ is invertible.
- `Papers.«arxiv-2310.02725».xiTheta`, `xiPsi`, `jacBlock1` .. `jacBlock4`, `plJacobian`,
  `plJacobianLinearMap`: derivative kernels $\Xi^{(\theta)}, \Xi^{(\psi)}$, $N \times N$ Jacobian
  blocks $\mathcal{H}^{(1)}, \ldots, \mathcal{H}^{(4)}$, full $2N \times 2N$ block Jacobian
  $\mathcal{J}$, and its associated continuous linear map.
- `Papers.«arxiv-2310.02725».hasFDerivAt_averagedNetworkRHS`, `plJacobian_mulVec_rotational`:
  Fréchet derivative of `averagedNetworkRHS` at $(\Phi, \Psi)$ and rotational zero mode of
  `plJacobian`.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{sec:phaselocked}` (`\label{eqs:phaselocked1}`, `\label{eq:pl1}`, `\label{eq:pl2}`,
  `\label{eq:existence}`): `pVec`, `qVec`, `pMatrix`, `qMatrix`,
  `isPhaseLockedState_iff_matrix_eq`, `isPhaseLockedState_of_isUnit_qMatrix`,
  `const_iso_of_phaseLocked_of_isUnit_pMatrix`.
- `\label{eq:ExpandPhase}`, `\label{eq:ExpandIsostable}`, `\label{eq:PhaseMatrix}`,
  `\label{eq:IsostableMatrix}`, `\label{eq:pljac}`, and `\label{sec:AppendixB}`
  (`\label{eqs:jacobian}`, `\label{eq:Hij1}`–`\label{eq:Hij4}`): `xiTheta`, `xiPsi`,
  `jacBlock1` .. `jacBlock4`, `plJacobian`, `plJacobianLinearMap`,
  `hasFDerivAt_averagedNetworkRHS`, `plJacobian_mulVec_rotational`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open scoped BigOperators Matrix

/-! ### General `1:1` phase-locked states and existence criteria -/

section GeneralPhaseLocked

variable {N : ℕ}

/-- Phase-coupling sum vector $p$ with entries $p_i = \sum_j w_{ij} H_1(\Phi_j - \Phi_i)$. -/
def pVec (w : Matrix (Fin N) (Fin N) ℝ) (H₁ : ℝ → ℝ) (Φ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, w i j * H₁ (Φ j - Φ i)

/-- Isostable-coupling sum vector $q$ with entries $q_i = \sum_j w_{ij} H_4(\Phi_j - \Phi_i)$. -/
def qVec (w : Matrix (Fin N) (Fin N) ℝ) (H₄ : ℝ → ℝ) (Φ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, w i j * H₄ (Φ j - Φ i)

/-- Phase-isostable coupling matrix $P$ with entries
$P_{ij} = -w_{ij} H_3(\Phi_j - \Phi_i) - \delta_{ij} \sum_k w_{ik} H_2(\Phi_k - \Phi_i)$. -/
def pMatrix (w : Matrix (Fin N) (Fin N) ℝ) (H₂ H₃ : ℝ → ℝ) (Φ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    -(w i j * H₃ (Φ j - Φ i)) - if i = j then ∑ k : Fin N, w i k * H₂ (Φ k - Φ i) else 0

/-- Amplitude-isostable coupling matrix $Q$ with entries
$Q_{ij} = -w_{ij} H_6(\Phi_j - \Phi_i)
  - \delta_{ij} \left(\sum_k w_{ik} H_5(\Phi_k - \Phi_i) + \kappa / \varepsilon\right)$. -/
noncomputable def qMatrix (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ) (H₅ H₆ : ℝ → ℝ)
    (Φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    -(w i j * H₆ (Φ j - Φ i)) -
      if i = j then (∑ k : Fin N, w i k * H₅ (Φ k - Φ i)) + κ / ε else 0

@[simp, grind =]
theorem pVec_apply (w : Matrix (Fin N) (Fin N) ℝ) (H₁ : ℝ → ℝ) (Φ : Fin N → ℝ) (i : Fin N) :
    pVec w H₁ Φ i = ∑ j : Fin N, w i j * H₁ (Φ j - Φ i) :=
  rfl

@[simp, grind =]
theorem qVec_apply (w : Matrix (Fin N) (Fin N) ℝ) (H₄ : ℝ → ℝ) (Φ : Fin N → ℝ) (i : Fin N) :
    qVec w H₄ Φ i = ∑ j : Fin N, w i j * H₄ (Φ j - Φ i) :=
  rfl

@[simp, grind =]
theorem pMatrix_apply (w : Matrix (Fin N) (Fin N) ℝ) (H₂ H₃ : ℝ → ℝ) (Φ : Fin N → ℝ)
    (i j : Fin N) :
    pMatrix w H₂ H₃ Φ i j =
      -(w i j * H₃ (Φ j - Φ i)) -
        if i = j then ∑ k : Fin N, w i k * H₂ (Φ k - Φ i) else 0 :=
  rfl

@[simp, grind =]
theorem qMatrix_apply (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ) (H₅ H₆ : ℝ → ℝ) (Φ : Fin N → ℝ)
    (i j : Fin N) :
    qMatrix κ ε w H₅ H₆ Φ i j =
      -(w i j * H₆ (Φ j - Φ i)) -
        if i = j then (∑ k : Fin N, w i k * H₅ (Φ k - Φ i)) + κ / ε else 0 :=
  rfl

private lemma pMatrix_mulVec_apply (w : Matrix (Fin N) (Fin N) ℝ) (H₂ H₃ : ℝ → ℝ)
    (Φ Ψ : Fin N → ℝ) (i : Fin N) :
    (pMatrix w H₂ H₃ Φ *ᵥ Ψ) i =
      -(∑ j : Fin N, w i j * (Ψ i * H₂ (Φ j - Φ i) + Ψ j * H₃ (Φ j - Φ i))) := by
  simp only [Matrix.mulVec, dotProduct, pMatrix_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul,
    Finset.sum_neg_distrib]
  have hsplit : ∑ j : Fin N, w i j * (Ψ i * H₂ (Φ j - Φ i) + Ψ j * H₃ (Φ j - Φ i)) =
      (∑ j : Fin N, w i j * H₂ (Φ j - Φ i)) * Ψ i +
        ∑ j : Fin N, w i j * H₃ (Φ j - Φ i) * Ψ j := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  ring

private lemma qMatrix_mulVec_apply (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ) (H₅ H₆ : ℝ → ℝ)
    (Φ Ψ : Fin N → ℝ) (i : Fin N) :
    (qMatrix κ ε w H₅ H₆ Φ *ᵥ Ψ) i =
      -(κ / ε) * Ψ i - ∑ j : Fin N, w i j * (Ψ i * H₅ (Φ j - Φ i) + Ψ j * H₆ (Φ j - Φ i)) := by
  simp only [Matrix.mulVec, dotProduct, qMatrix_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul,
    Finset.sum_neg_distrib]
  have hsplit : ∑ j : Fin N, w i j * (Ψ i * H₅ (Φ j - Φ i) + Ψ j * H₆ (Φ j - Φ i)) =
      (∑ j : Fin N, w i j * H₅ (Φ j - Φ i)) * Ψ i +
        ∑ j : Fin N, w i j * H₆ (Φ j - Φ i) * Ψ j := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  ring

private lemma sum_three_split (w : Matrix (Fin N) (Fin N) ℝ) (F₁ F₂ F₃ : ℝ → ℝ)
    (Φ Ψ : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, w i j * (F₁ (Φ j - Φ i) + Ψ i * F₂ (Φ j - Φ i) + Ψ j * F₃ (Φ j - Φ i)) =
      (∑ j : Fin N, w i j * F₁ (Φ j - Φ i)) +
        ∑ j : Fin N, w i j * (Ψ i * F₂ (Φ j - Φ i) + Ψ j * F₃ (Φ j - Φ i)) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix characterization of general `1:1` phase-locked states: for $\varepsilon \ne 0$,
$(\Phi, \Psi, \Omega)$ is a phase-locked state if and only if $Q \Psi = q$ and
$(\Omega - \omega) \mathbf{1} = \varepsilon (p - P \Psi)$. -/
theorem isPhaseLockedState_iff_matrix_eq {ω κ ε : ℝ} (hε : ε ≠ 0)
    (w : Matrix (Fin N) (Fin N) ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Φ Ψ : Fin N → ℝ) (Ω : ℝ) :
    IsPhaseLockedState ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ Ω ↔
      qMatrix κ ε w H₅ H₆ Φ *ᵥ Ψ = qVec w H₄ Φ ∧
      (Ω - ω) • (fun _ : Fin N ↦ (1 : ℝ)) = ε • (pVec w H₁ Φ - pMatrix w H₂ H₃ Φ *ᵥ Ψ) := by
  rw [isPhaseLockedState_def]
  constructor
  · rintro ⟨hphase, hiso⟩
    refine ⟨?_, ?_⟩
    · ext i
      have hi := hiso i
      rw [averagedIsoRHS_def, sum_three_split] at hi
      rw [qMatrix_mulVec_apply, qVec_apply]
      have hmul := congrArg (· / ε) hi
      field_simp [hε] at hmul ⊢
      linarith
    · ext i
      have hi := hphase i
      rw [averagedPhaseRHS_def, sum_three_split] at hi
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one, pVec_apply,
        pMatrix_mulVec_apply, sub_neg_eq_add]
      linarith
  · rintro ⟨hq, hp⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := congrFun hp i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one, pVec_apply,
        pMatrix_mulVec_apply, sub_neg_eq_add] at hi
      rw [averagedPhaseRHS_def, sum_three_split]
      linarith
    · have hi := congrFun hq i
      rw [qMatrix_mulVec_apply, qVec_apply] at hi
      rw [averagedIsoRHS_def, sum_three_split]
      have hmul := congrArg (ε * ·) hi
      field_simp [hε] at hmul
      linarith

/-- Explicit existence criterion when $Q$ is invertible: for $\varepsilon \ne 0$ and `IsUnit Q`,
`IsPhaseLockedState` holds if and only if $\Psi = Q^{-1} q$ and
$(\Omega - \omega) \mathbf{1} = \varepsilon (p - P Q^{-1} q)$. -/
theorem isPhaseLockedState_of_isUnit_qMatrix {ω κ ε : ℝ} (hε : ε ≠ 0)
    (w : Matrix (Fin N) (Fin N) ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Φ Ψ : Fin N → ℝ) (Ω : ℝ) (hQ : IsUnit (qMatrix κ ε w H₅ H₆ Φ)) :
    IsPhaseLockedState ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ Ω ↔
      Ψ = (qMatrix κ ε w H₅ H₆ Φ)⁻¹ *ᵥ qVec w H₄ Φ ∧
      (Ω - ω) • (fun _ : Fin N ↦ (1 : ℝ)) =
        ε • (pVec w H₁ Φ - pMatrix w H₂ H₃ Φ *ᵥ ((qMatrix κ ε w H₅ H₆ Φ)⁻¹ *ᵥ qVec w H₄ Φ)) := by
  rw [isPhaseLockedState_iff_matrix_eq hε]
  have hQdet : IsUnit (qMatrix κ ε w H₅ H₆ Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  constructor
  · rintro ⟨hq, hp⟩
    have hΨ : Ψ = (qMatrix κ ε w H₅ H₆ Φ)⁻¹ *ᵥ qVec w H₄ Φ := by
      rw [← hq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]
    exact ⟨hΨ, hΨ ▸ hp⟩
  · rintro ⟨hΨ, hp⟩
    refine ⟨?_, hΨ.symm ▸ hp⟩
    rw [hΨ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mulVec]

/-- Constant-isostable property for `1:1` phase-locked trajectories: if $\varepsilon \ne 0$ and
$P$ is invertible, any trajectory $\psi(t)$ satisfying the phase-locked phase equation for fixed
$\Phi$ and $\Omega$ satisfies $P \psi(t) = p - ((\Omega - \omega) / \varepsilon) \mathbf{1}$, so
$\psi(t)$ is constant in $t$. -/
theorem const_iso_of_phaseLocked_of_isUnit_pMatrix {ω ε : ℝ} (hε : ε ≠ 0)
    (w : Matrix (Fin N) (Fin N) ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Φ : Fin N → ℝ) (Ω : ℝ)
    (hP : IsUnit (pMatrix w H₂ H₃ Φ)) (ψ : ℝ → Fin N → ℝ)
    (hphase : ∀ t : ℝ, ∀ i : Fin N, averagedPhaseRHS ω ε w H₁ H₂ H₃ Φ (ψ t) i = Ω) :
    (∀ t : ℝ, pMatrix w H₂ H₃ Φ *ᵥ ψ t =
      pVec w H₁ Φ - ((Ω - ω) / ε) • (fun _ : Fin N ↦ (1 : ℝ))) ∧
    ∀ t₁ t₂ : ℝ, ψ t₁ = ψ t₂ := by
  have hlin : ∀ t : ℝ, pMatrix w H₂ H₃ Φ *ᵥ ψ t =
      pVec w H₁ Φ - ((Ω - ω) / ε) • (fun _ : Fin N ↦ (1 : ℝ)) := fun t ↦ by
    ext i
    have hi := hphase t i
    rw [averagedPhaseRHS_def, sum_three_split] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, pVec_apply,
      pMatrix_mulVec_apply]
    have hdiv := congrArg (· / ε) hi
    field_simp [hε] at hdiv ⊢
    linarith
  refine ⟨hlin, fun t₁ t₂ ↦ ?_⟩
  have hPdet : IsUnit (pMatrix w H₂ H₃ Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hinv := congrArg ((pMatrix w H₂ H₃ Φ)⁻¹ *ᵥ ·) ((hlin t₁).trans (hlin t₂).symm)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec] using hinv

end GeneralPhaseLocked

/-! ### General `2N × 2N` block Jacobian and rotational zero mode -/

section GeneralJacobian

variable {N : ℕ}

/-- Phase-coupling derivative kernel
$\Xi^{(\theta)}_{ij} = H_1'(\Phi_j - \Phi_i) + \Psi_i H_2'(\Phi_j - \Phi_i)
  + \Psi_j H_3'(\Phi_j - \Phi_i)$. -/
noncomputable def xiTheta (H₁ H₂ H₃ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i j : Fin N) : ℝ :=
  deriv H₁ (Φ j - Φ i) + Ψ i * deriv H₂ (Φ j - Φ i) + Ψ j * deriv H₃ (Φ j - Φ i)

/-- Isostable-coupling derivative kernel
$\Xi^{(\psi)}_{ij} = H_4'(\Phi_j - \Phi_i) + \Psi_i H_5'(\Phi_j - \Phi_i)
  + \Psi_j H_6'(\Phi_j - \Phi_i)$. -/
noncomputable def xiPsi (H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i j : Fin N) : ℝ :=
  deriv H₄ (Φ j - Φ i) + Ψ i * deriv H₅ (Φ j - Φ i) + Ψ j * deriv H₆ (Φ j - Φ i)

/-- Upper-left $N \times N$ Jacobian block $\mathcal{H}^{(1)}(\Phi)$ with entries
$\varepsilon w_{ij} \Xi^{(\theta)}_{ij} - \varepsilon \delta_{ij} \sum_k w_{ik}
  \Xi^{(\theta)}_{ik}$. -/
noncomputable def jacBlock1 (ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ε * w i j * xiTheta H₁ H₂ H₃ Φ Ψ i j -
    if i = j then ε * ∑ k : Fin N, w i k * xiTheta H₁ H₂ H₃ Φ Ψ i k else 0

/-- Upper-right $N \times N$ Jacobian block $\mathcal{H}^{(2)}(\Phi)$ with entries
$\varepsilon w_{ij} H_3(\Phi_j - \Phi_i) + \varepsilon \delta_{ij} \sum_k w_{ik}
  H_2(\Phi_k - \Phi_i)$. -/
def jacBlock2 (ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₂ H₃ : ℝ → ℝ) (Φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ε * w i j * H₃ (Φ j - Φ i) +
    if i = j then ε * ∑ k : Fin N, w i k * H₂ (Φ k - Φ i) else 0

/-- Lower-left $N \times N$ Jacobian block $\mathcal{H}^{(3)}(\Phi)$ with entries
$\varepsilon w_{ij} \Xi^{(\psi)}_{ij} - \varepsilon \delta_{ij} \sum_k w_{ik}
  \Xi^{(\psi)}_{ik}$. -/
noncomputable def jacBlock3 (ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ε * w i j * xiPsi H₄ H₅ H₆ Φ Ψ i j -
    if i = j then ε * ∑ k : Fin N, w i k * xiPsi H₄ H₅ H₆ Φ Ψ i k else 0

/-- Lower-right $N \times N$ Jacobian block $\mathcal{H}^{(4)}(\Phi)$ with entries
$\varepsilon w_{ij} H_6(\Phi_j - \Phi_i) + \delta_{ij} \left(\kappa + \varepsilon \sum_k w_{ik}
  H_5(\Phi_k - \Phi_i)\right)$. -/
def jacBlock4 (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₅ H₆ : ℝ → ℝ) (Φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ε * w i j * H₆ (Φ j - Φ i) +
    if i = j then κ + ε * ∑ k : Fin N, w i k * H₅ (Φ k - Φ i) else 0

/-- Full $2N \times 2N$ block Jacobian $\mathcal{J}$ of the averaged $O(\varepsilon^2)$
phase-isostable network equations at $(\Phi, \Psi)$. -/
noncomputable def plJacobian (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (jacBlock1 ε w H₁ H₂ H₃ Φ Ψ) (jacBlock2 ε w H₂ H₃ Φ)
    (jacBlock3 ε w H₄ H₅ H₆ Φ Ψ) (jacBlock4 κ ε w H₅ H₆ Φ)

@[simp, grind =]
theorem xiTheta_apply (H₁ H₂ H₃ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i j : Fin N) :
    xiTheta H₁ H₂ H₃ Φ Ψ i j =
      deriv H₁ (Φ j - Φ i) + Ψ i * deriv H₂ (Φ j - Φ i) + Ψ j * deriv H₃ (Φ j - Φ i) :=
  rfl

@[simp, grind =]
theorem xiPsi_apply (H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i j : Fin N) :
    xiPsi H₄ H₅ H₆ Φ Ψ i j =
      deriv H₄ (Φ j - Φ i) + Ψ i * deriv H₅ (Φ j - Φ i) + Ψ j * deriv H₆ (Φ j - Φ i) :=
  rfl

@[simp, grind =]
theorem jacBlock1_apply (ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i j : Fin N) :
    jacBlock1 ε w H₁ H₂ H₃ Φ Ψ i j =
      ε * w i j * xiTheta H₁ H₂ H₃ Φ Ψ i j -
        if i = j then ε * ∑ k : Fin N, w i k * xiTheta H₁ H₂ H₃ Φ Ψ i k else 0 :=
  rfl

@[simp, grind =]
theorem jacBlock2_apply (ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₂ H₃ : ℝ → ℝ) (Φ : Fin N → ℝ) (i j : Fin N) :
    jacBlock2 ε w H₂ H₃ Φ i j =
      ε * w i j * H₃ (Φ j - Φ i) +
        if i = j then ε * ∑ k : Fin N, w i k * H₂ (Φ k - Φ i) else 0 :=
  rfl

@[simp, grind =]
theorem jacBlock3_apply (ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i j : Fin N) :
    jacBlock3 ε w H₄ H₅ H₆ Φ Ψ i j =
      ε * w i j * xiPsi H₄ H₅ H₆ Φ Ψ i j -
        if i = j then ε * ∑ k : Fin N, w i k * xiPsi H₄ H₅ H₆ Φ Ψ i k else 0 :=
  rfl

@[simp, grind =]
theorem jacBlock4_apply (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₅ H₆ : ℝ → ℝ) (Φ : Fin N → ℝ) (i j : Fin N) :
    jacBlock4 κ ε w H₅ H₆ Φ i j =
      ε * w i j * H₆ (Φ j - Φ i) +
        if i = j then κ + ε * ∑ k : Fin N, w i k * H₅ (Φ k - Φ i) else 0 :=
  rfl

theorem plJacobian_def (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) :
    plJacobian κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ =
      Matrix.fromBlocks (jacBlock1 ε w H₁ H₂ H₃ Φ Ψ) (jacBlock2 ε w H₂ H₃ Φ)
        (jacBlock3 ε w H₄ H₅ H₆ Φ Ψ) (jacBlock4 κ ε w H₅ H₆ Φ) :=
  rfl

/-- Continuous linear map on $(\mathrm{Fin}\,N \to \mathbb{R}) \times
(\mathrm{Fin}\,N \to \mathbb{R})$ represented by the block Jacobian `plJacobian`. -/
noncomputable def plJacobianLinearMap (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (jacBlock1 ε w H₁ H₂ H₃ Φ Ψ *ᵥ v.1 + jacBlock2 ε w H₂ H₃ Φ *ᵥ v.2,
         jacBlock3 ε w H₄ H₅ H₆ Φ Ψ *ᵥ v.1 + jacBlock4 κ ε w H₅ H₆ Φ *ᵥ v.2)
      map_add' := fun u v ↦ by ext i <;> simp [Matrix.mulVec_add] <;> ring
      map_smul' := fun c v ↦ by ext i <;> simp [Matrix.mulVec_smul] }

@[simp, grind =]
theorem plJacobianLinearMap_apply (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (v : (Fin N → ℝ) × (Fin N → ℝ)) :
    plJacobianLinearMap κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ v =
      (jacBlock1 ε w H₁ H₂ H₃ Φ Ψ *ᵥ v.1 + jacBlock2 ε w H₂ H₃ Φ *ᵥ v.2,
       jacBlock3 ε w H₄ H₅ H₆ Φ Ψ *ᵥ v.1 + jacBlock4 κ ε w H₅ H₆ Φ *ᵥ v.2) :=
  rfl

private lemma hasFDerivAt_coord_phase_term (H : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i j : Fin N)
    {d : ℝ} (hH : HasDerivAt H d (Φ j - Φ i)) :
    HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ H (x.1 j - x.1 i))
      (d • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))) -
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))))) (Φ, Ψ) := by
  have hdiff : HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ x.1 j - x.1 i)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))) -
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)))) (Φ, Ψ) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).hasFDerivAt).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).hasFDerivAt)
  exact hH.comp_hasFDerivAt (Φ, Ψ) hdiff

private lemma hasFDerivAt_coupling_coord (c₀ c₁ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (F₁ F₂ F₃ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (i : Fin N)
    (hF₁ : ∀ j : Fin N, HasDerivAt F₁ (deriv F₁ (Φ j - Φ i)) (Φ j - Φ i))
    (hF₂ : ∀ j : Fin N, HasDerivAt F₂ (deriv F₂ (Φ j - Φ i)) (Φ j - Φ i))
    (hF₃ : ∀ j : Fin N, HasDerivAt F₃ (deriv F₃ (Φ j - Φ i)) (Φ j - Φ i))
    (L : ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ)
    (hL : ∀ v : (Fin N → ℝ) × (Fin N → ℝ),
      L v = c₁ * v.2 i + ε * ∑ j : Fin N, w i j *
        ((deriv F₁ (Φ j - Φ i) + Ψ i * deriv F₂ (Φ j - Φ i) +
            Ψ j * deriv F₃ (Φ j - Φ i)) * (v.1 j - v.1 i) +
          v.2 i * F₂ (Φ j - Φ i) + v.2 j * F₃ (Φ j - Φ i))) :
    HasFDerivAt
      (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
        c₀ + c₁ * x.2 i + ε * ∑ j : Fin N, w i j *
          (F₁ (x.1 j - x.1 i) + x.2 i * F₂ (x.1 j - x.1 i) + x.2 j * F₃ (x.1 j - x.1 i)))
      L (Φ, Ψ) := by
  let proj1 : Fin N → (((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))
  let proj2 : Fin N → (((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))
  have hterm : ∀ j : Fin N,
      HasFDerivAt
        (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
          w i j * (F₁ (x.1 j - x.1 i) + x.2 i * F₂ (x.1 j - x.1 i) + x.2 j * F₃ (x.1 j - x.1 i)))
        (w i j • (deriv F₁ (Φ j - Φ i) • (proj1 j - proj1 i) +
          (Ψ i • (deriv F₂ (Φ j - Φ i) • (proj1 j - proj1 i)) + F₂ (Φ j - Φ i) • proj2 i) +
          (Ψ j • (deriv F₃ (Φ j - Φ i) • (proj1 j - proj1 i)) + F₃ (Φ j - Φ i) • proj2 j)))
        (Φ, Ψ) := fun j ↦
    (((hasFDerivAt_coord_phase_term F₁ Φ Ψ i j (hF₁ j)).add
      (((proj2 i).hasFDerivAt).mul (hasFDerivAt_coord_phase_term F₂ Φ Ψ i j (hF₂ j)))).add
      (((proj2 j).hasFDerivAt).mul (hasFDerivAt_coord_phase_term F₃ Φ Ψ i j (hF₃ j)))).const_mul
      (w i j)
  have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hall := ((hasFDerivAt_const c₀ (Φ, Ψ)).add
    ((proj2 i).hasFDerivAt.const_mul c₁)).add (hsum.const_mul ε)
  have hEq :
      L = (0 + c₁ • proj2 i) + ε • ∑ j : Fin N,
        w i j • (deriv F₁ (Φ j - Φ i) • (proj1 j - proj1 i) +
          (Ψ i • (deriv F₂ (Φ j - Φ i) • (proj1 j - proj1 i)) + F₂ (Φ j - Φ i) • proj2 i) +
          (Ψ j • (deriv F₃ (Φ j - Φ i) • (proj1 j - proj1 i)) + F₃ (Φ j - Φ i) • proj2 j)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hL v]
    simp only [zero_add, add_apply, smul_apply, sum_apply, sub_apply,
      proj1, proj2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hall.congr_fderiv hEq.symm

/-- Exact linearization of the averaged phase-isostable vector field: if $H_1, \ldots, H_6$ have
derivatives at every phase difference $\Phi_j - \Phi_i$, then the Fréchet derivative of
`averagedNetworkRHS` at $(\Phi, \Psi)$ is `plJacobianLinearMap`. -/
theorem hasFDerivAt_averagedNetworkRHS (ω κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ)
    (hH₁ : ∀ i j : Fin N, HasDerivAt H₁ (deriv H₁ (Φ j - Φ i)) (Φ j - Φ i))
    (hH₂ : ∀ i j : Fin N, HasDerivAt H₂ (deriv H₂ (Φ j - Φ i)) (Φ j - Φ i))
    (hH₃ : ∀ i j : Fin N, HasDerivAt H₃ (deriv H₃ (Φ j - Φ i)) (Φ j - Φ i))
    (hH₄ : ∀ i j : Fin N, HasDerivAt H₄ (deriv H₄ (Φ j - Φ i)) (Φ j - Φ i))
    (hH₅ : ∀ i j : Fin N, HasDerivAt H₅ (deriv H₅ (Φ j - Φ i)) (Φ j - Φ i))
    (hH₆ : ∀ i j : Fin N, HasDerivAt H₆ (deriv H₆ (Φ j - Φ i)) (Φ j - Φ i)) :
    HasFDerivAt (averagedNetworkRHS ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆)
      (plJacobianLinearMap κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ) (Φ, Ψ) := by
  let L := plJacobianLinearMap κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ
  have h1 : HasFDerivAt
      (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ averagedPhaseRHS ω ε w H₁ H₂ H₃ x.1 x.2)
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp L) (Φ, Ψ) := by
    rw [hasFDerivAt_pi']
    intro i
    have hfun : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ averagedPhaseRHS ω ε w H₁ H₂ H₃ x.1 x.2 i) =
        fun x ↦ ω + 0 * x.2 i + ε * ∑ j : Fin N, w i j *
          (H₁ (x.1 j - x.1 i) + x.2 i * H₂ (x.1 j - x.1 i) + x.2 j * H₃ (x.1 j - x.1 i)) := by
      ext x
      simp [averagedPhaseRHS_def]
    rw [hfun]
    refine hasFDerivAt_coupling_coord ω 0 ε w H₁ H₂ H₃ Φ Ψ i (hH₁ i) (hH₂ i) (hH₃ i) _ fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', L, plJacobianLinearMap_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, jacBlock1_apply, jacBlock2_apply, xiTheta_apply, zero_mul, zero_add,
      sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : HasFDerivAt
      (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ averagedIsoRHS κ ε w H₄ H₅ H₆ x.1 x.2)
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp L) (Φ, Ψ) := by
    rw [hasFDerivAt_pi']
    intro i
    have hfun : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ averagedIsoRHS κ ε w H₄ H₅ H₆ x.1 x.2 i) =
        fun x ↦ 0 + κ * x.2 i + ε * ∑ j : Fin N, w i j *
          (H₄ (x.1 j - x.1 i) + x.2 i * H₅ (x.1 j - x.1 i) + x.2 j * H₆ (x.1 j - x.1 i)) := by
      ext x
      simp [averagedIsoRHS_def]
    rw [hfun]
    refine hasFDerivAt_coupling_coord 0 κ ε w H₄ H₅ H₆ Φ Ψ i (hH₄ i) (hH₅ i) (hH₆ i) _ fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', L, plJacobianLinearMap_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, jacBlock3_apply, jacBlock4_apply, xiPsi_apply, sub_mul, add_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [show (∑ j : Fin N, ε * w i j * H₆ (Φ j - Φ i) * v.2 j) +
          (κ * v.2 i + ∑ k : Fin N, ε * (w i k * H₅ (Φ k - Φ i)) * v.2 i) =
        κ * v.2 i + ((∑ j : Fin N, ε * w i j * H₆ (Φ j - Φ i) * v.2 j) +
          ∑ k : Fin N, ε * (w i k * H₅ (Φ k - Φ i)) * v.2 i) by ring]
    rw [← add_assoc, add_comm ((∑ j : Fin N, _) - _), add_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod := h1.prodMk h2
  have hLeq :
      L = ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp L).prod
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp L) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  exact hprod.congr_fderiv hLeq.symm

/-- Rotational zero mode of the block Jacobian: uniform phase perturbations
$(1, \ldots, 1, 0, \ldots, 0)$ always lie in the kernel of `plJacobian`. -/
theorem plJacobian_mulVec_rotational (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) :
    plJacobian κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ *ᵥ Sum.elim (fun _ : Fin N ↦ (1 : ℝ)) 0 = 0 := by
  rw [plJacobian_def, Matrix.fromBlocks_mulVec]
  ext (i | i)
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply, Function.comp_def, Sum.elim_inr,
      Matrix.mulVec, dotProduct, jacBlock1_apply, mul_one, mul_zero, Finset.sum_const_zero,
      add_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum, mul_assoc, sub_self]
  · simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, Function.comp_def, Sum.elim_inl,
      Matrix.mulVec, dotProduct, jacBlock3_apply, mul_one, mul_zero, Finset.sum_const_zero,
      add_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum, mul_assoc, sub_self]

/-- Subtracting $\mu I$ from a $2 \times 2$ block matrix shifts only the diagonal blocks. -/
theorem fromBlocks_sub_smul_one {n R : Type*} [DecidableEq n] [Ring R]
    (A B C D : Matrix n n R) (μ : R) :
    Matrix.fromBlocks A B C D - μ • (1 : Matrix (n ⊕ n) (n ⊕ n) R) =
      Matrix.fromBlocks (A - μ • 1) B C (D - μ • 1) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j <;> simp [hij]
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij]

end GeneralJacobian

end Papers.arxiv_2310_02725
