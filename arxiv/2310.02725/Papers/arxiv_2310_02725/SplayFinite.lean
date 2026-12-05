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

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2310_02725.PhaseLockedExistence

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite-`N` Splay State Existence, Row-Circulant Jacobian Blocks, and Mode Factorization

Existence and spectral block diagonalization of the finite-$N$ splay (rotating-wave / uniform
incoherent) `1:1` phase-locked state in the averaged $O(\varepsilon^2)$ phase-isostable oscillator
network equations of Nicks, Allen, and Coombes, *Insights into oscillator network dynamics using a
phase-isostable framework* (`arXiv:2310.02725v1`).

Under all-to-all coupling $w_{ij} = 1 / N$ and $2\pi$-periodic interaction functions
$H_1, \ldots, H_6$, uniformly spaced phases $\Phi_i = 2\pi i / N$ form a `1:1` phase-locked state
with explicit common isostable coordinate $\Psi$ and collective frequency $\Omega$ expressed in
terms of discrete sums $\beta_k = \sum_{j=0}^{N-1} H_k(2\pi j / N)$. Each $N \times N$ Jacobian
block $\mathcal{H}^{(1)}, \ldots, \mathcal{H}^{(4)}$ is a row-circulant matrix, so all four blocks
commute and $\det(\mathcal{J}_{\mathbb{C}} - \mu I_{2N})$ factors across Fourier modes
$q \in \{0, \ldots, N - 1\}$ into $2 \times 2$ mode determinants $\det(\Lambda_q - \mu I_2)$, with
mode $q = 0$ splitting into the rotational zero eigenvalue and the transverse synchrony-like mode
$\lambda_0^{(4)} = \kappa + (\varepsilon / N)(\beta_5 + \beta_6)$.

## Main declarations

- `Papers.«arxiv-2310.02725».splayBeta`, `splayPsi`, `splayOmega`: discrete interaction sum
  $\beta_k$, common isostable coordinate $\Psi$, and collective frequency $\Omega$ of the
  finite-$N$ splay state.
- `Papers.«arxiv-2310.02725».periodic_splayPhase_sub`, `sum_splayPhase_sub`,
  `isPhaseLockedState_splay`: modular splay-phase difference invariance for $2\pi$-periodic
  functions and existence of the finite-$N$ splay `1:1` phase-locked state.
- `Papers.«arxiv-2310.02725».splayBlock1Row` .. `splayBlock4Row`,
  `jacBlock1_splay_eq_rowCirculant` .. `jacBlock4_splay_eq_rowCirculant`: first-row generators and
  row-circulant identifications for the four splay Jacobian blocks.
- `Papers.«arxiv-2310.02725».splayLambda1` .. `splayLambda4`, `splayModeMatrix`,
  `det_plJacobian_splay_sub_smul_one`: mode-$q$ block eigenvalues $\lambda_q^{(1)}, \ldots,
  \lambda_q^{(4)}$, $2 \times 2$ Fourier-mode matrix $\Lambda_q$, and characteristic determinant
  factorization over `Fin N`.
- `Papers.«arxiv-2310.02725».splayLambda1_zero`, `splayLambda3_zero`, `splayLambda4_zero`,
  `det_splayModeMatrix_zero_sub_smul_one`: $q = 0$ mode evaluations and rotational zero-eigenvalue
  factorization.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{sec:splay}` (`\label{eq:finiteNsplay}`): `splayBeta`, `splayPsi`, `splayOmega`,
  `periodic_splayPhase_sub`, `sum_splayPhase_sub`, `isPhaseLockedState_splay`.
- `\label{eqs:lambdaq}` (`\label{eq:lambdaq1}`, `\label{eq:lambdaq3}`), `\label{eq:splayeigs}`:
  `splayBlock1Row` .. `splayBlock4Row`, `jacBlock1_splay_eq_rowCirculant` ..
  `jacBlock4_splay_eq_rowCirculant`, `splayLambda1` .. `splayLambda4`, `splayModeMatrix`,
  `det_plJacobian_splay_sub_smul_one`, `splayLambda1_zero`, `splayLambda3_zero`,
  `splayLambda4_zero`, `det_splayModeMatrix_zero_sub_smul_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open scoped BigOperators Matrix

section SplayFiniteN

/-- Discrete splay sum $\beta_k = \sum_{j=0}^{N-1} H(2\pi j / N)$ over the uniformly spaced phases
`splayPhase N`. -/
noncomputable def splayBeta (N : ℕ) (H : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, H (splayPhase N j)

/-- Common isostable coordinate $\Psi = -\varepsilon \beta_4 / (N \kappa + \varepsilon (\beta_5 +
\beta_6))$ of the finite-$N$ globally coupled splay state. -/
noncomputable def splayPsi (N : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) : ℝ :=
  -(ε * splayBeta N H₄) / (N * κ + ε * (splayBeta N H₅ + splayBeta N H₆))

/-- Collective frequency $\Omega = \omega + (\varepsilon / N)(\beta_1 + \Psi (\beta_2 + \beta_3))$
of the finite-$N$ globally coupled splay state. -/
noncomputable def splayOmega (N : ℕ) (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) : ℝ :=
  ω + (ε / N) * (splayBeta N H₁ +
    splayPsi N κ ε H₄ H₅ H₆ * (splayBeta N H₂ + splayBeta N H₃))

theorem splayBeta_def (N : ℕ) (H : ℝ → ℝ) :
    splayBeta N H = ∑ j : Fin N, H (splayPhase N j) :=
  rfl

theorem splayPsi_def (N : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) :
    splayPsi N κ ε H₄ H₅ H₆ =
      -(ε * splayBeta N H₄) / (N * κ + ε * (splayBeta N H₅ + splayBeta N H₆)) :=
  rfl

theorem splayOmega_def (N : ℕ) (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) :
    splayOmega N ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ =
      ω + (ε / N) * (splayBeta N H₁ +
        splayPsi N κ ε H₄ H₅ H₆ * (splayBeta N H₂ + splayBeta N H₃)) :=
  rfl

/-- Modular difference identity for splay phases: for $N \ge 1$ and any $2\pi$-periodic function
$H$, $H(\Phi_j - \Phi_i) = H(\Phi_{(j - i) \bmod N})$. -/
theorem periodic_splayPhase_sub {N : ℕ} (hN : 1 ≤ N) {H : ℝ → ℝ}
    (hper : Function.Periodic H (2 * Real.pi)) (i j : Fin N) :
    H (splayPhase N j - splayPhase N i) = H (splayPhase N (j - i)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have harg : splayPhase N j - splayPhase N i = splayPhase N (j - i) := by
      simp only [splayPhase_apply, Fin.sub_val_of_le hij, Nat.cast_sub hij]
      field_simp [hN0]
    rw [harg]
  · push Not at hij
    have hval : ((j - i : Fin N) : ℕ) = N + (j : ℕ) - (i : ℕ) := by
      rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
      omega
    have harg : splayPhase N (j - i) = (splayPhase N j - splayPhase N i) + 2 * Real.pi := by
      simp only [splayPhase_apply, hval]
      rw [Nat.cast_sub (by omega : (i : ℕ) ≤ N + (j : ℕ)), Nat.cast_add]
      field_simp [hN0]
      ring
    rw [harg, hper]

/-- Translation invariance of splay-phase sums: for $N \ge 1$ and any $2\pi$-periodic function
$H$, $\sum_{j=0}^{N-1} H(\Phi_j - \Phi_i) = \beta_H$ independently of the node index $i$. -/
theorem sum_splayPhase_sub {N : ℕ} (hN : 1 ≤ N) {H : ℝ → ℝ}
    (hper : Function.Periodic H (2 * Real.pi)) (i : Fin N) :
    ∑ j : Fin N, H (splayPhase N j - splayPhase N i) = splayBeta N H := by
  have : NeZero N := ⟨by omega⟩
  rw [splayBeta_def, Finset.sum_congr rfl fun j _ ↦ periodic_splayPhase_sub hN hper i j]
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl

/-- Existence of the finite-$N$ splay `1:1` phase-locked state: for $N \ge 1$, global coupling
$w_{ij} = 1 / N$, $2\pi$-periodic $H_1, \ldots, H_6$, and
$N \kappa + \varepsilon (\beta_5 + \beta_6) \ne 0$, `(splayPhase N, fun _ ↦ splayPsi ...,
splayOmega ...)` satisfies `IsPhaseLockedState`. -/
theorem isPhaseLockedState_splay {N : ℕ} (hN : 1 ≤ N) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi))
    (hdenom : (N : ℝ) * κ + ε * (splayBeta N H₅ + splayBeta N H₆) ≠ 0) :
    IsPhaseLockedState ω κ ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆
      (splayPhase N) (fun _ ↦ splayPsi N κ ε H₄ H₅ H₆)
      (splayOmega N ω κ ε H₁ H₂ H₃ H₄ H₅ H₆) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isPhaseLockedState_def]
  set Ψ := splayPsi N κ ε H₄ H₅ H₆
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [averagedPhaseRHS_def, splayOmega_def]
    have hsum : ∑ j : Fin N, globalCoupling N i j *
          (H₁ (splayPhase N j - splayPhase N i) + Ψ * H₂ (splayPhase N j - splayPhase N i) +
            Ψ * H₃ (splayPhase N j - splayPhase N i)) =
        (1 / (N : ℝ)) * (splayBeta N H₁ + Ψ * (splayBeta N H₂ + splayBeta N H₃)) := by
      simp only [globalCoupling_apply, ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_splayPhase_sub hN h1, sum_splayPhase_sub hN h2, sum_splayPhase_sub hN h3]
      ring
    rw [hsum]
    dsimp only [Ψ]
    field_simp [hN0]
  · rw [averagedIsoRHS_def]
    have hsum : ∑ j : Fin N, globalCoupling N i j *
          (H₄ (splayPhase N j - splayPhase N i) + Ψ * H₅ (splayPhase N j - splayPhase N i) +
            Ψ * H₆ (splayPhase N j - splayPhase N i)) =
        (1 / (N : ℝ)) * (splayBeta N H₄ + Ψ * (splayBeta N H₅ + splayBeta N H₆)) := by
      simp only [globalCoupling_apply, ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_splayPhase_sub hN h4, sum_splayPhase_sub hN h5, sum_splayPhase_sub hN h6]
      ring
    have hΨ_eq :
        Ψ * ((N : ℝ) * κ + ε * (splayBeta N H₅ + splayBeta N H₆)) = -(ε * splayBeta N H₄) := by
      dsimp only [Ψ]
      rw [splayPsi_def]
      exact div_mul_cancel₀ _ hdenom
    rw [hsum]
    field_simp [hN0]
    calc κ * Ψ * (N : ℝ) + ε * (splayBeta N H₄ + Ψ * (splayBeta N H₅ + splayBeta N H₆))
        = Ψ * ((N : ℝ) * κ + ε * (splayBeta N H₅ + splayBeta N H₆)) +
            ε * splayBeta N H₄ := by ring
      _ = -(ε * splayBeta N H₄) + ε * splayBeta N H₄ := by rw [hΨ_eq]
      _ = (N : ℝ) * 0 := by ring

private lemma periodic_deriv {H : ℝ → ℝ} (hper : Function.Periodic H (2 * Real.pi)) :
    Function.Periodic (deriv H) (2 * Real.pi) := fun x ↦ by
  have hcomp : H = fun t ↦ H (t + 2 * Real.pi) := by
    ext t
    exact (hper t).symm
  rw [← deriv_comp_add_const H (2 * Real.pi) x]
  exact congrArg (fun f ↦ deriv f x) hcomp.symm

/-- First-row generator for the circulant Jacobian block $\mathcal{H}^{(1)}$ at the finite-$N$
splay state. -/
noncomputable def splayBlock1Row (N : ℕ) [NeZero N] (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ)
    (m : Fin N) : ℝ :=
  (ε / N) * ((deriv H₁ (splayPhase N m) + Ψ * (deriv H₂ (splayPhase N m) +
    deriv H₃ (splayPhase N m))) -
    if m = 0 then splayBeta N (deriv H₁) +
      Ψ * (splayBeta N (deriv H₂) + splayBeta N (deriv H₃)) else 0)

/-- First-row generator for the circulant Jacobian block $\mathcal{H}^{(2)}$ at the finite-$N$
splay state. -/
noncomputable def splayBlock2Row (N : ℕ) [NeZero N] (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (m : Fin N) : ℝ :=
  (ε / N) * (H₃ (splayPhase N m) + if m = 0 then splayBeta N H₂ else 0)

/-- First-row generator for the circulant Jacobian block $\mathcal{H}^{(3)}$ at the finite-$N$
splay state. -/
noncomputable def splayBlock3Row (N : ℕ) [NeZero N] (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (m : Fin N) : ℝ :=
  (ε / N) * ((deriv H₄ (splayPhase N m) + Ψ * (deriv H₅ (splayPhase N m) +
    deriv H₆ (splayPhase N m))) -
    if m = 0 then splayBeta N (deriv H₄) +
      Ψ * (splayBeta N (deriv H₅) + splayBeta N (deriv H₆)) else 0)

/-- First-row generator for the circulant Jacobian block $\mathcal{H}^{(4)}$ at the finite-$N$
splay state. -/
noncomputable def splayBlock4Row (N : ℕ) [NeZero N] (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (m : Fin N) : ℝ :=
  (ε / N) * (H₆ (splayPhase N m) + if m = 0 then splayBeta N H₅ else 0) +
    if m = 0 then κ else 0

theorem splayBlock1Row_def (N : ℕ) [NeZero N] (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) (m : Fin N) :
    splayBlock1Row N ε H₁ H₂ H₃ Ψ m =
      (ε / N) * ((deriv H₁ (splayPhase N m) + Ψ * (deriv H₂ (splayPhase N m) +
        deriv H₃ (splayPhase N m))) -
        if m = 0 then splayBeta N (deriv H₁) +
          Ψ * (splayBeta N (deriv H₂) + splayBeta N (deriv H₃)) else 0) :=
  rfl

theorem splayBlock2Row_def (N : ℕ) [NeZero N] (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (m : Fin N) :
    splayBlock2Row N ε H₂ H₃ m =
      (ε / N) * (H₃ (splayPhase N m) + if m = 0 then splayBeta N H₂ else 0) :=
  rfl

theorem splayBlock3Row_def (N : ℕ) [NeZero N] (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (m : Fin N) :
    splayBlock3Row N ε H₄ H₅ H₆ Ψ m =
      (ε / N) * ((deriv H₄ (splayPhase N m) + Ψ * (deriv H₅ (splayPhase N m) +
        deriv H₆ (splayPhase N m))) -
        if m = 0 then splayBeta N (deriv H₄) +
          Ψ * (splayBeta N (deriv H₅) + splayBeta N (deriv H₆)) else 0) :=
  rfl

theorem splayBlock4Row_def (N : ℕ) [NeZero N] (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (m : Fin N) :
    splayBlock4Row N κ ε H₅ H₆ m =
      (ε / N) * (H₆ (splayPhase N m) + if m = 0 then splayBeta N H₅ else 0) +
        if m = 0 then κ else 0 :=
  rfl

private lemma jacBlockDeriv_splay_eq_rowCirculant {N : ℕ} [NeZero N] (ε : ℝ)
    (F₁ F₂ F₃ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic F₁ (2 * Real.pi)) (h2 : Function.Periodic F₂ (2 * Real.pi))
    (h3 : Function.Periodic F₃ (2 * Real.pi)) :
    jacBlock1 ε (globalCoupling N) F₁ F₂ F₃ (splayPhase N) (fun _ ↦ Ψ) =
      Matrix.rowCirculant (splayBlock1Row N ε F₁ F₂ F₃ Ψ) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  ext i j
  rw [jacBlock1_apply, Matrix.rowCirculant_apply, splayBlock1Row_def]
  have hxi : ∀ k : Fin N, xiTheta F₁ F₂ F₃ (splayPhase N) (fun _ ↦ Ψ) i k =
      deriv F₁ (splayPhase N (k - i)) +
        Ψ * (deriv F₂ (splayPhase N (k - i)) + deriv F₃ (splayPhase N (k - i))) := fun k ↦ by
    rw [xiTheta_apply, periodic_splayPhase_sub hN (periodic_deriv h1),
      periodic_splayPhase_sub hN (periodic_deriv h2),
      periodic_splayPhase_sub hN (periodic_deriv h3)]
    ring
  have hsum : ∑ k : Fin N, (globalCoupling N) i k *
        xiTheta F₁ F₂ F₃ (splayPhase N) (fun _ ↦ Ψ) i k =
      (1 / (N : ℝ)) * (splayBeta N (deriv F₁) +
        Ψ * (splayBeta N (deriv F₂) + splayBeta N (deriv F₃))) := by
    simp only [globalCoupling_apply, ← Finset.mul_sum, hxi]
    congr 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : ∀ f : ℝ → ℝ, ∑ k : Fin N, f (splayPhase N (k - i)) = splayBeta N f := fun f ↦
      Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl
    rw [hshift, hshift, hshift]
  rw [hxi j, hsum, globalCoupling_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, sub_self]
    ring
  · simp only [hij, sub_ne_zero.mpr (Ne.symm hij), ↓reduceIte, sub_zero]
    ring

/-- At the finite-$N$ globally coupled splay state, the upper-left Jacobian block
$\mathcal{H}^{(1)}$ equals `Matrix.rowCirculant (splayBlock1Row N ε H₁ H₂ H₃ Ψ)`. -/
theorem jacBlock1_splay_eq_rowCirculant {N : ℕ} [NeZero N] (ε : ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) :
    jacBlock1 ε (globalCoupling N) H₁ H₂ H₃ (splayPhase N) (fun _ ↦ Ψ) =
      Matrix.rowCirculant (splayBlock1Row N ε H₁ H₂ H₃ Ψ) :=
  jacBlockDeriv_splay_eq_rowCirculant ε H₁ H₂ H₃ Ψ h1 h2 h3

/-- At the finite-$N$ globally coupled splay state, the upper-right Jacobian block
$\mathcal{H}^{(2)}$ equals `Matrix.rowCirculant (splayBlock2Row N ε H₂ H₃)`. -/
theorem jacBlock2_splay_eq_rowCirculant {N : ℕ} [NeZero N] (ε : ℝ)
    (H₂ H₃ : ℝ → ℝ)
    (h2 : Function.Periodic H₂ (2 * Real.pi)) (h3 : Function.Periodic H₃ (2 * Real.pi)) :
    jacBlock2 ε (globalCoupling N) H₂ H₃ (splayPhase N) =
      Matrix.rowCirculant (splayBlock2Row N ε H₂ H₃) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  ext i j
  rw [jacBlock2_apply, Matrix.rowCirculant_apply, splayBlock2Row_def]
  have hsum : ∑ k : Fin N, (globalCoupling N) i k * H₂ (splayPhase N k - splayPhase N i) =
      (1 / (N : ℝ)) * splayBeta N H₂ := by
    simp only [globalCoupling_apply, ← Finset.mul_sum, sum_splayPhase_sub hN h2]
  rw [periodic_splayPhase_sub hN h3, hsum, globalCoupling_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, sub_self]
    ring
  · simp only [hij, sub_ne_zero.mpr (Ne.symm hij), ↓reduceIte, add_zero]
    ring

/-- At the finite-$N$ globally coupled splay state, the lower-left Jacobian block
$\mathcal{H}^{(3)}$ equals `Matrix.rowCirculant (splayBlock3Row N ε H₄ H₅ H₆ Ψ)`. -/
theorem jacBlock3_splay_eq_rowCirculant {N : ℕ} [NeZero N] (ε : ℝ)
    (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (h4 : Function.Periodic H₄ (2 * Real.pi)) (h5 : Function.Periodic H₅ (2 * Real.pi))
    (h6 : Function.Periodic H₆ (2 * Real.pi)) :
    jacBlock3 ε (globalCoupling N) H₄ H₅ H₆ (splayPhase N) (fun _ ↦ Ψ) =
      Matrix.rowCirculant (splayBlock3Row N ε H₄ H₅ H₆ Ψ) :=
  jacBlockDeriv_splay_eq_rowCirculant ε H₄ H₅ H₆ Ψ h4 h5 h6

/-- At the finite-$N$ globally coupled splay state, the lower-right Jacobian block
$\mathcal{H}^{(4)}$ equals `Matrix.rowCirculant (splayBlock4Row N κ ε H₅ H₆)`. -/
theorem jacBlock4_splay_eq_rowCirculant {N : ℕ} [NeZero N] (κ ε : ℝ)
    (H₅ H₆ : ℝ → ℝ)
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi)) :
    jacBlock4 κ ε (globalCoupling N) H₅ H₆ (splayPhase N) =
      Matrix.rowCirculant (splayBlock4Row N κ ε H₅ H₆) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  ext i j
  rw [jacBlock4_apply, Matrix.rowCirculant_apply, splayBlock4Row_def]
  have hsum : ∑ k : Fin N, (globalCoupling N) i k * H₅ (splayPhase N k - splayPhase N i) =
      (1 / (N : ℝ)) * splayBeta N H₅ := by
    simp only [globalCoupling_apply, ← Finset.mul_sum, sum_splayPhase_sub hN h5]
  rw [periodic_splayPhase_sub hN h6, hsum, globalCoupling_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, sub_self]
    ring
  · simp only [hij, sub_ne_zero.mpr (Ne.symm hij), ↓reduceIte, add_zero]
    ring

/-- Mode-$q$ eigenvalue $\lambda_q^{(1)}$ of the circulant Jacobian block $\mathcal{H}^{(1)}$ for
the finite-$N$ splay state. -/
noncomputable def splayLambda1 (N : ℕ) (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) : ℂ :=
  ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
    ((deriv H₁ (splayPhase N m) +
        Ψ * (deriv H₂ (splayPhase N m) + deriv H₃ (splayPhase N m)) : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) - 1)

/-- Mode-$q$ eigenvalue $\lambda_q^{(2)}$ of the circulant Jacobian block $\mathcal{H}^{(2)}$ for
the finite-$N$ splay state. -/
noncomputable def splayLambda2 (N : ℕ) (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (q : ℕ) : ℂ :=
  ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
    ((H₃ (splayPhase N m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) +
      (H₂ (splayPhase N m) : ℂ))

/-- Mode-$q$ eigenvalue $\lambda_q^{(3)}$ of the circulant Jacobian block $\mathcal{H}^{(3)}$ for
the finite-$N$ splay state. -/
noncomputable def splayLambda3 (N : ℕ) (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) : ℂ :=
  ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
    ((deriv H₄ (splayPhase N m) +
        Ψ * (deriv H₅ (splayPhase N m) + deriv H₆ (splayPhase N m)) : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) - 1)

/-- Mode-$q$ eigenvalue $\lambda_q^{(4)}$ of the circulant Jacobian block $\mathcal{H}^{(4)}$ for
the finite-$N$ splay state. -/
noncomputable def splayLambda4 (N : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (q : ℕ) : ℂ :=
  ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
    ((H₆ (splayPhase N m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) +
      (H₅ (splayPhase N m) : ℂ)) + (κ : ℂ)

theorem splayLambda1_def (N : ℕ) (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) :
    splayLambda1 N ε H₁ H₂ H₃ Ψ q =
      ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
        ((deriv H₁ (splayPhase N m) +
            Ψ * (deriv H₂ (splayPhase N m) + deriv H₃ (splayPhase N m)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) - 1) :=
  rfl

theorem splayLambda2_def (N : ℕ) (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (q : ℕ) :
    splayLambda2 N ε H₂ H₃ q =
      ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
        ((H₃ (splayPhase N m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) +
          (H₂ (splayPhase N m) : ℂ)) :=
  rfl

theorem splayLambda3_def (N : ℕ) (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) :
    splayLambda3 N ε H₄ H₅ H₆ Ψ q =
      ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
        ((deriv H₄ (splayPhase N m) +
            Ψ * (deriv H₅ (splayPhase N m) + deriv H₆ (splayPhase N m)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) - 1) :=
  rfl

theorem splayLambda4_def (N : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (q : ℕ) :
    splayLambda4 N κ ε H₅ H₆ q =
      ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
        ((H₆ (splayPhase N m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) +
          (H₅ (splayPhase N m) : ℂ)) + (κ : ℂ) :=
  rfl

/-- Fourier-mode $2 \times 2$ stability matrix $\Lambda_q$ for mode $q$ of the finite-$N$ splay
state. -/
noncomputable def splayModeMatrix (N : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ : ℝ) (q : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => splayLambda1 N ε H₁ H₂ H₃ Ψ q | 0, 1 => splayLambda2 N ε H₂ H₃ q
    | 1, 0 => splayLambda3 N ε H₄ H₅ H₆ Ψ q | 1, 1 => splayLambda4 N κ ε H₅ H₆ q

@[simp, grind =]
theorem splayModeMatrix_apply (N : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ : ℝ) (q : ℕ) (a b : Fin 2) :
    splayModeMatrix N κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q a b = match a, b with
      | 0, 0 => splayLambda1 N ε H₁ H₂ H₃ Ψ q | 0, 1 => splayLambda2 N ε H₂ H₃ q
      | 1, 0 => splayLambda3 N ε H₄ H₅ H₆ Ψ q | 1, 1 => splayLambda4 N κ ε H₅ H₆ q :=
  rfl

private lemma exp_root_pow_pow (N q m : ℕ) :
    ((Complex.exp (2 * (Real.pi * Complex.I) / N) : ℂ) ^ q) ^ m =
      Complex.exp (2 * (Real.pi * (Complex.I * (m * q))) / N) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma eval_circulantPoly_splayBlock1Row {N : ℕ} [NeZero N] (ε : ℝ)
    (F₁ F₂ F₃ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) :
    (Matrix.circulantPoly (fun m : Fin N ↦ (splayBlock1Row N ε F₁ F₂ F₃ Ψ m : ℂ))).eval
        ((Complex.exp (2 * (Real.pi * Complex.I) / N) : ℂ) ^ q) =
      splayLambda1 N ε F₁ F₂ F₃ Ψ q := by
  rw [Matrix.eval_circulantPoly, splayLambda1_def]
  simp only [splayBlock1Row_def, Complex.ofReal_mul, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, apply_ite Complex.ofReal,
    Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.val_zero, pow_zero, mul_one]
  have hbeta :
      ((splayBeta N (deriv F₁) +
          Ψ * (splayBeta N (deriv F₂) + splayBeta N (deriv F₃)) : ℝ) : ℂ) =
      ∑ m : Fin N, ((deriv F₁ (splayPhase N m) +
          Ψ * (deriv F₂ (splayPhase N m) + deriv F₃ (splayPhase N m)) : ℝ) : ℂ) := by
    simp only [splayBeta_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hbeta]
  have hsum_sub :
      ∑ x : Fin N, ((deriv F₁ (splayPhase N x) +
            Ψ * (deriv F₂ (splayPhase N x) + deriv F₃ (splayPhase N x)) : ℝ) : ℂ) *
          ((Complex.exp (2 * (Real.pi * Complex.I) / N) : ℂ) ^ q) ^ (x : ℕ) -
        ∑ m : Fin N, ((deriv F₁ (splayPhase N m) +
            Ψ * (deriv F₂ (splayPhase N m) + deriv F₃ (splayPhase N m)) : ℝ) : ℂ) =
      ∑ x : Fin N, ((deriv F₁ (splayPhase N x) +
            Ψ * (deriv F₂ (splayPhase N x) + deriv F₃ (splayPhase N x)) : ℝ) : ℂ) *
          (((Complex.exp (2 * (Real.pi * Complex.I) / N) : ℂ) ^ q) ^ (x : ℕ) - 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [exp_root_pow_pow]

private lemma eval_circulantPoly_splayBlock2Row {N : ℕ} [NeZero N] (ε : ℝ)
    (F₂ F₃ : ℝ → ℝ) (q : ℕ) :
    (Matrix.circulantPoly (fun m : Fin N ↦ (splayBlock2Row N ε F₂ F₃ m : ℂ))).eval
        ((Complex.exp (2 * (Real.pi * Complex.I) / N) : ℂ) ^ q) =
      splayLambda2 N ε F₂ F₃ q := by
  rw [Matrix.eval_circulantPoly, splayLambda2_def]
  simp only [splayBlock2Row_def, Complex.ofReal_mul, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, apply_ite Complex.ofReal,
    Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.val_zero, pow_zero, mul_one, splayBeta_def, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [exp_root_pow_pow]

private lemma eval_circulantPoly_splayBlock4Row {N : ℕ} [NeZero N] (κ ε : ℝ)
    (H₅ H₆ : ℝ → ℝ) (q : ℕ) :
    (Matrix.circulantPoly (fun m : Fin N ↦ (splayBlock4Row N κ ε H₅ H₆ m : ℂ))).eval
        ((Complex.exp (2 * (Real.pi * Complex.I) / N) : ℂ) ^ q) =
      splayLambda4 N κ ε H₅ H₆ q := by
  rw [Matrix.eval_circulantPoly, splayLambda4_def]
  simp only [splayBlock4Row_def, Complex.ofReal_add, Complex.ofReal_mul, add_mul,
    Finset.sum_add_distrib, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_zero, pow_zero, mul_one]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Fin.val_zero, pow_zero, mul_one, splayBeta_def,
    Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [exp_root_pow_pow]

private lemma rowCirculant_mul_eq_rowCirculant {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (a b : Fin N → R) :
    Matrix.rowCirculant a * Matrix.rowCirculant b =
      Matrix.rowCirculant (fun k ↦ ∑ m : Fin N, a m * b (k - m)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.rowCirculant_apply]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun l ↦ ?_
  simp only [Equiv.subRight_apply, show j - l = (j - i) - (l - i) by abel]

private lemma eval_circulantPoly_mul {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    {r : R} (hr : r ^ N = 1) (a b : Fin N → R) :
    (Matrix.circulantPoly (fun k : Fin N ↦ ∑ m : Fin N, a m * b (k - m))).eval r =
      (Matrix.circulantPoly a).eval r * (Matrix.circulantPoly b).eval r := by
  have h1 := congrFun (Matrix.rowCirculant_mulVec_pow hr
    (fun k : Fin N ↦ ∑ m : Fin N, a m * b (k - m))) 0
  rw [← rowCirculant_mul_eq_rowCirculant, ← Matrix.mulVec_mulVec,
    Matrix.rowCirculant_mulVec_pow hr b, Matrix.mulVec_smul,
    Matrix.rowCirculant_mulVec_pow hr a, smul_smul] at h1
  simp only [Pi.smul_apply, Fin.val_zero, pow_zero, smul_eq_mul, mul_one] at h1
  rw [← h1, mul_comm]

/-- Characteristic determinant factorization for the finite-$N$ globally coupled splay state:
for $N \ge 1$, global coupling $w_{ij} = 1 / N$, and $2\pi$-periodic $H_1, \ldots, H_6$,
$\det(\mathcal{J}_{\mathbb{C}} - \mu I_{2N}) = \prod_{q=0}^{N-1} \left((\lambda_q^{(1)} - \mu)
(\lambda_q^{(4)} - \mu) - \lambda_q^{(2)} \lambda_q^{(3)}\right)$. -/
theorem det_plJacobian_splay_sub_smul_one {N : ℕ} (hN : 1 ≤ N) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi))
    (μ : ℂ) :
    ((plJacobian κ ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆
        (splayPhase N) (fun _ ↦ Ψ)).map Complex.ofReal - μ • 1).det =
      ∏ q : Fin N,
        ((splayLambda1 N ε H₁ H₂ H₃ Ψ q - μ) * (splayLambda4 N κ ε H₅ H₆ q - μ) -
          splayLambda2 N ε H₂ H₃ q * splayLambda3 N ε H₄ H₅ H₆ Ψ q) := by
  have : NeZero N := ⟨by omega⟩
  let a₁ : Fin N → ℂ := fun m ↦ (splayBlock1Row N ε H₁ H₂ H₃ Ψ m : ℂ) - if m = 0 then μ else 0
  let a₂ : Fin N → ℂ := fun m ↦ (splayBlock2Row N ε H₂ H₃ m : ℂ)
  let a₃ : Fin N → ℂ := fun m ↦ (splayBlock3Row N ε H₄ H₅ H₆ Ψ m : ℂ)
  let a₄ : Fin N → ℂ := fun m ↦ (splayBlock4Row N κ ε H₅ H₆ m : ℂ) - if m = 0 then μ else 0
  have hB1 : (jacBlock1 ε (globalCoupling N) H₁ H₂ H₃ (splayPhase N) (fun _ ↦ Ψ)).map
        Complex.ofReal - μ • 1 = Matrix.rowCirculant a₁ := by
    rw [jacBlock1_splay_eq_rowCirculant ε H₁ H₂ H₃ Ψ h1 h2 h3, Matrix.map_rowCirculant,
      ← Matrix.rowCirculant_single_one, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_sub]
    congr 1
    ext m
    by_cases hm : m = 0 <;> simp [a₁, hm]
  have hB2 : (jacBlock2 ε (globalCoupling N) H₂ H₃ (splayPhase N)).map Complex.ofReal =
      Matrix.rowCirculant a₂ := by
    rw [jacBlock2_splay_eq_rowCirculant ε H₂ H₃ h2 h3, Matrix.map_rowCirculant]
  have hB3 : (jacBlock3 ε (globalCoupling N) H₄ H₅ H₆ (splayPhase N) (fun _ ↦ Ψ)).map
        Complex.ofReal = Matrix.rowCirculant a₃ := by
    rw [jacBlock3_splay_eq_rowCirculant ε H₄ H₅ H₆ Ψ h4 h5 h6, Matrix.map_rowCirculant]
  have hB4 : (jacBlock4 κ ε (globalCoupling N) H₅ H₆ (splayPhase N)).map Complex.ofReal - μ • 1 =
      Matrix.rowCirculant a₄ := by
    rw [jacBlock4_splay_eq_rowCirculant κ ε H₅ H₆ h5 h6, Matrix.map_rowCirculant,
      ← Matrix.rowCirculant_single_one, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_sub]
    congr 1
    ext m
    by_cases hm : m = 0 <;> simp [a₄, hm]
  have hmap : (plJacobian κ ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆
        (splayPhase N) (fun _ ↦ Ψ)).map Complex.ofReal =
      Matrix.fromBlocks
        ((jacBlock1 ε (globalCoupling N) H₁ H₂ H₃ (splayPhase N) (fun _ ↦ Ψ)).map Complex.ofReal)
        ((jacBlock2 ε (globalCoupling N) H₂ H₃ (splayPhase N)).map Complex.ofReal)
        ((jacBlock3 ε (globalCoupling N) H₄ H₅ H₆ (splayPhase N) (fun _ ↦ Ψ)).map Complex.ofReal)
        ((jacBlock4 κ ε (globalCoupling N) H₅ H₆ (splayPhase N)).map Complex.ofReal) := by
    rw [plJacobian_def]
    ext (i | i) (j | j) <;> rfl
  rw [hmap, fromBlocks_sub_smul_one, hB1, hB2, hB3, hB4,
    Matrix.det_fromBlocks_of_commute_bottom (Matrix.rowCirculant_mul_comm a₃ a₄),
    rowCirculant_mul_eq_rowCirculant, rowCirculant_mul_eq_rowCirculant, ← Matrix.rowCirculant_sub]
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  rw [Matrix.det_rowCirculant_eq_prod_eval hζ]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hr : ((Complex.exp (2 * Real.pi * Complex.I / N) : ℂ) ^ (q : ℕ)) ^ N = 1 := by
    rw [← pow_mul, mul_comm (q : ℕ) N, pow_mul, hζ.pow_eq_one, one_pow]
  rw [Matrix.circulantPoly_sub, Polynomial.eval_sub,
    eval_circulantPoly_mul hr a₁ a₄, eval_circulantPoly_mul hr a₂ a₃]
  have he1 :
      (Matrix.circulantPoly a₁).eval ((Complex.exp (2 * Real.pi * Complex.I / N) : ℂ) ^ (q : ℕ)) =
        splayLambda1 N ε H₁ H₂ H₃ Ψ q - μ := by
    change (Matrix.circulantPoly ((fun m ↦ (splayBlock1Row N ε H₁ H₂ H₃ Ψ m : ℂ)) -
      fun m ↦ if m = 0 then μ else 0)).eval _ = _
    rw [Matrix.circulantPoly_sub, Polynomial.eval_sub,
      show (Complex.exp (2 * ↑Real.pi * Complex.I / ↑N) : ℂ) =
        Complex.exp (2 * (↑Real.pi * Complex.I) / ↑N) by ring_nf,
      eval_circulantPoly_splayBlock1Row]
    simp [Matrix.eval_circulantPoly]
  have he2 :
      (Matrix.circulantPoly a₂).eval ((Complex.exp (2 * Real.pi * Complex.I / N) : ℂ) ^ (q : ℕ)) =
        splayLambda2 N ε H₂ H₃ q := by
    rw [show (Complex.exp (2 * ↑Real.pi * Complex.I / ↑N) : ℂ) =
      Complex.exp (2 * (↑Real.pi * Complex.I) / ↑N) by ring_nf]
    exact eval_circulantPoly_splayBlock2Row ε H₂ H₃ q
  have he3 :
      (Matrix.circulantPoly a₃).eval ((Complex.exp (2 * Real.pi * Complex.I / N) : ℂ) ^ (q : ℕ)) =
        splayLambda3 N ε H₄ H₅ H₆ Ψ q := by
    rw [show (Complex.exp (2 * ↑Real.pi * Complex.I / ↑N) : ℂ) =
      Complex.exp (2 * (↑Real.pi * Complex.I) / ↑N) by ring_nf]
    exact eval_circulantPoly_splayBlock1Row ε H₄ H₅ H₆ Ψ q
  have he4 :
      (Matrix.circulantPoly a₄).eval ((Complex.exp (2 * Real.pi * Complex.I / N) : ℂ) ^ (q : ℕ)) =
        splayLambda4 N κ ε H₅ H₆ q - μ := by
    change (Matrix.circulantPoly ((fun m ↦ (splayBlock4Row N κ ε H₅ H₆ m : ℂ)) -
      fun m ↦ if m = 0 then μ else 0)).eval _ = _
    rw [Matrix.circulantPoly_sub, Polynomial.eval_sub,
      show (Complex.exp (2 * ↑Real.pi * Complex.I / ↑N) : ℂ) =
        Complex.exp (2 * (↑Real.pi * Complex.I) / ↑N) by ring_nf,
      eval_circulantPoly_splayBlock4Row]
    simp [Matrix.eval_circulantPoly]
  rw [he1, he2, he3, he4]

/-- The $q = 0$ phase-mode block eigenvalue vanishes: $\lambda_0^{(1)} = 0$. -/
@[simp, grind =]
theorem splayLambda1_zero (N : ℕ) (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) :
    splayLambda1 N ε H₁ H₂ H₃ Ψ 0 = 0 := by
  simp [splayLambda1_def]

/-- The $q = 0$ amplitude-phase coupling block eigenvalue vanishes: $\lambda_0^{(3)} = 0$. -/
@[simp, grind =]
theorem splayLambda3_zero (N : ℕ) (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    splayLambda3 N ε H₄ H₅ H₆ Ψ 0 = 0 := by
  simp [splayLambda3_def]

/-- The $q = 0$ amplitude-mode block eigenvalue equals $\kappa + (\varepsilon / N)(\beta_5 +
\beta_6)$. -/
theorem splayLambda4_zero (N : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) :
    splayLambda4 N κ ε H₅ H₆ 0 =
      ((κ + (ε / N) * (splayBeta N H₅ + splayBeta N H₆) : ℝ) : ℂ) := by
  simp only [splayLambda4_def, splayBeta_def, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
    mul_one, Finset.sum_add_distrib, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

/-- The $q = 0$ Fourier-mode determinant factors into the rotational zero mode and the transverse
mode: $\det(\Lambda_0 - \mu I_2) = (-\mu) (\lambda_0^{(4)} - \mu)$. -/
theorem det_splayModeMatrix_zero_sub_smul_one (N : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (μ : ℂ) :
    (splayModeMatrix N κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ 0 - μ • 1).det =
      (-μ) * (((κ + (ε / N) * (splayBeta N H₅ + splayBeta N H₆) : ℝ) : ℂ) - μ) := by
  rw [Matrix.det_fin_two]
  simp [splayLambda4_zero]

end SplayFiniteN

end Papers.arxiv_2310_02725
