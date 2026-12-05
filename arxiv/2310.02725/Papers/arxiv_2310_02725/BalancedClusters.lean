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

public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2310_02725.SplayFinite
public import Papers.arxiv_2310_02725.SynchronyStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Balanced `M`-Cluster States, Block-Circulant Jacobians, and Spectral Factorization

Existence, block-circulant Jacobian structure, and characteristic polynomial factorization for
balanced $M$-cluster `1:1` phase-locked states ($N = M m$ oscillators in $M$ clusters of size $m$)
in globally coupled networks of Nicks, Allen, and Coombes, *Insights into oscillator network
dynamics using a phase-isostable framework* (`arXiv:2310.02725v1`).

## Main declarations

- `Papers.«arxiv-2310.02725».balancedPhase`, `balancedSigma`, `balancedPsi`, `balancedOmega`,
  `isBalancedClusterPhaseLocked`, `isPhaseLockedState_balanced_iff`,
  `isPhaseLockedState_balancedCluster`: balanced $M$-cluster existence and `IsPhaseLockedState`
  bridge via `finProdFinEquiv`.
- `Papers.«arxiv-2310.02725».balancedA1` .. `balancedA4`, `balancedB1` .. `balancedB4`,
  `balancedLambda`, `balancedModeLambda1` .. `balancedModeLambda4`, `balancedModeMatrix`,
  `balancedModeMatrix_eq_splayModeMatrix`: intracluster/intercluster coefficients and $2 \times 2$
  mode matrices.
- `Papers.«arxiv-2310.02725».balancedJacBlock1` .. `balancedJacBlock4`, `balancedJacobian`,
  `plJacobian_reindex_eq_balancedJacobian`, `jacBlock1_balanced` .. `jacBlock4_balanced`,
  `det_balancedJacobian_sub_smul_one`, `det_plJacobian_balancedCluster_sub_smul_one`,
  `det_balancedJacobian_splay_case`, `det_balancedJacobian_sync_case`: Jacobian blocks,
  `plJacobian` bridge, Kronecker decompositions, and determinant factorizations.
- `Papers.«arxiv-2310.02725».counterexample_balanced_b3_typo`: Stuart–Landau / MF-CGLE
  balanced-cluster counterexample to the printed $b_i^{(3)}$ formula.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`),
`\label{sec:balancedclusters}` (lines 441–504).
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open scoped BigOperators Kronecker Matrix

section BalancedClusterExistence

/-- Balanced $M$-cluster phase configuration $\Phi(c, r) = 2\pi c / M$. -/
noncomputable def balancedPhase (M m : ℕ) (x : Fin M × Fin m) : ℝ := 2 * Real.pi * (x.1 : ℕ) / M

/-- Collective discrete cluster sum $\sigma_k = \sum_{j=0}^{M-1} H(2\pi j / M)$. -/
noncomputable def balancedSigma (M : ℕ) (H : ℝ → ℝ) : ℝ :=
  ∑ j : Fin M, H (2 * Real.pi * (j : ℕ) / M)

/-- Common isostable coordinate $\Psi$ of a balanced $M$-cluster state. -/
noncomputable def balancedPsi (M : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) : ℝ :=
  -(ε * balancedSigma M H₄) / (M * κ + ε * (balancedSigma M H₅ + balancedSigma M H₆))

/-- Collective frequency $\Omega$ of a balanced $M$-cluster state. -/
noncomputable def balancedOmega (M : ℕ) (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) : ℝ :=
  ω + (ε / M) * (balancedSigma M H₁ +
    balancedPsi M κ ε H₄ H₅ H₆ * (balancedSigma M H₂ + balancedSigma M H₃))

@[simp, grind =] theorem balancedPhase_apply (M m : ℕ) (x : Fin M × Fin m) :
    balancedPhase M m x = 2 * Real.pi * (x.1 : ℕ) / M := rfl
theorem balancedSigma_def (M : ℕ) (H : ℝ → ℝ) :
    balancedSigma M H = ∑ j : Fin M, H (2 * Real.pi * (j : ℕ) / M) := rfl
theorem balancedPsi_def (M : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) :
    balancedPsi M κ ε H₄ H₅ H₆ =
      -(ε * balancedSigma M H₄) / (M * κ + ε * (balancedSigma M H₅ + balancedSigma M H₆)) := rfl
theorem balancedOmega_def (M : ℕ) (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) :
    balancedOmega M ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ = ω + (ε / M) * (balancedSigma M H₁ +
      balancedPsi M κ ε H₄ H₅ H₆ * (balancedSigma M H₂ + balancedSigma M H₃)) := rfl

/-- Agreement between `balancedSigma M H` and `splayBeta M H`. -/
theorem balancedSigma_eq_splayBeta (M : ℕ) (H : ℝ → ℝ) : balancedSigma M H = splayBeta M H := rfl

/-- Agreement between `balancedPsi` and `splayPsi`. -/
theorem balancedPsi_eq_splayPsi (M : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) :
    balancedPsi M κ ε H₄ H₅ H₆ = splayPsi M κ ε H₄ H₅ H₆ := rfl

/-- Agreement between `balancedOmega` and `splayOmega`. -/
theorem balancedOmega_eq_splayOmega (M : ℕ) (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) :
    balancedOmega M ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ = splayOmega M ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ := rfl

private lemma periodic_balanced_sub {M : ℕ} (hM : 1 ≤ M) {H : ℝ → ℝ}
    (hper : Function.Periodic H (2 * Real.pi)) (c d : Fin M) :
    H (2 * Real.pi * (d : ℕ) / M - 2 * Real.pi * (c : ℕ) / M) =
      H (2 * Real.pi * ((d - c : Fin M) : ℕ) / M) := periodic_splayPhase_sub hM hper c d

private lemma sum_balanced_sub {M m : ℕ} (hM : 1 ≤ M) {H : ℝ → ℝ}
    (hper : Function.Periodic H (2 * Real.pi)) (c : Fin M) :
    ∑ y : Fin M × Fin m, H (2 * Real.pi * (y.1 : ℕ) / M - 2 * Real.pi * (c : ℕ) / M) =
      (m : ℝ) * balancedSigma M H := by
  have : NeZero M := ⟨by omega⟩
  rw [Fintype.sum_prod_type]
  have hinner (d : Fin M) :
      ∑ _r : Fin m, H (2 * Real.pi * (d : ℕ) / M - 2 * Real.pi * (c : ℕ) / M) =
        (m : ℝ) * H (2 * Real.pi * ((d - c : Fin M) : ℕ) / M) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      periodic_balanced_sub hM hper c d]
  simp_rw [hinner, ← Finset.mul_sum]
  exact congrArg ((m : ℝ) * ·) (Fintype.sum_equiv (Equiv.subRight c) _ _ fun _ ↦ rfl)

private lemma periodic_deriv_twoPi {H : ℝ → ℝ} (hper : Function.Periodic H (2 * Real.pi)) :
    Function.Periodic (deriv H) (2 * Real.pi) := fun x ↦ by
  rw [← deriv_comp_add_const H (2 * Real.pi) x]
  exact congrArg (fun f ↦ deriv f x) (funext fun t ↦ hper t)

/-- Existence of balanced $M$-cluster `1:1` phase-locked states on
$\mathrm{Fin}\,M \times \mathrm{Fin}\,m$ under global coupling and $2\pi$-periodic $H_1, \ldots,
H_6$ when $M \kappa + \varepsilon (\sigma_5 + \sigma_6) \ne 0$. -/
theorem isBalancedClusterPhaseLocked {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi))
    (hdenom : (M : ℝ) * κ + ε * (balancedSigma M H₅ + balancedSigma M H₆) ≠ 0) :
    let Ψ := balancedPsi M κ ε H₄ H₅ H₆; let Ω := balancedOmega M ω κ ε H₁ H₂ H₃ H₄ H₅ H₆
    (∀ x : Fin M × Fin m, ω + ε * ∑ y : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
      (H₁ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₂ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₃ (balancedPhase M m y - balancedPhase M m x)) = Ω) ∧
    (∀ x : Fin M × Fin m, κ * Ψ + ε * ∑ y : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
      (H₄ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₅ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₆ (balancedPhase M m y - balancedPhase M m x)) = 0) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set Ψ := balancedPsi M κ ε H₄ H₅ H₆; set Ω := balancedOmega M ω κ ε H₁ H₂ H₃ H₄ H₅ H₆
  have hsum_gen {F₁ F₂ F₃ : ℝ → ℝ} (p1 : Function.Periodic F₁ (2 * Real.pi))
      (p2 : Function.Periodic F₂ (2 * Real.pi)) (p3 : Function.Periodic F₃ (2 * Real.pi))
      (x : Fin M × Fin m) :
      ∑ y : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
        (F₁ (balancedPhase M m y - balancedPhase M m x) +
          Ψ * F₂ (balancedPhase M m y - balancedPhase M m x) +
          Ψ * F₃ (balancedPhase M m y - balancedPhase M m x)) =
      ((1 : ℝ) / M) * (balancedSigma M F₁ + Ψ * (balancedSigma M F₂ + balancedSigma M F₃)) := by
    simp only [balancedPhase_apply, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_balanced_sub hM p1, sum_balanced_sub hM p2, sum_balanced_sub hM p3]
    field_simp [hM0, hm0]; ring
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hsum_gen h1 h2 h3 x]; dsimp only [Ω]; rw [balancedOmega_def]; ring
  · have hΨ_eq : Ψ * ((M : ℝ) * κ + ε * (balancedSigma M H₅ + balancedSigma M H₆)) =
        -(ε * balancedSigma M H₄) := by
      dsimp only [Ψ]; rw [balancedPsi_def]; exact div_mul_cancel₀ _ hdenom
    rw [hsum_gen h4 h5 h6 x]; field_simp [hM0]; linear_combination hΨ_eq

/-- Reindexing equivalence between `IsPhaseLockedState` on $\mathrm{Fin}\,(M m)$ and the
balanced-cluster locking equations on $\mathrm{Fin}\,M \times \mathrm{Fin}\,m$. -/
theorem isPhaseLockedState_balanced_iff (M m : ℕ) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ Ω : ℝ) :
    IsPhaseLockedState ω κ ε (globalCoupling (M * m)) H₁ H₂ H₃ H₄ H₅ H₆
      (balancedPhase M m ∘ finProdFinEquiv.symm) (fun _ ↦ Ψ) Ω ↔
    (∀ x : Fin M × Fin m, ω + ε * ∑ y : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
      (H₁ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₂ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₃ (balancedPhase M m y - balancedPhase M m x)) = Ω) ∧
    (∀ x : Fin M × Fin m, κ * Ψ + ε * ∑ y : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
      (H₄ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₅ (balancedPhase M m y - balancedPhase M m x) +
        Ψ * H₆ (balancedPhase M m y - balancedPhase M m x)) = 0) := by
  have hsum_eq (F₁ F₂ F₃ : ℝ → ℝ) (x : Fin M × Fin m) :
      ∑ j : Fin (M * m), globalCoupling (M * m) (finProdFinEquiv x) j *
        (F₁ ((balancedPhase M m ∘ finProdFinEquiv.symm) j -
            (balancedPhase M m ∘ finProdFinEquiv.symm) (finProdFinEquiv x)) +
          Ψ * F₂ ((balancedPhase M m ∘ finProdFinEquiv.symm) j -
            (balancedPhase M m ∘ finProdFinEquiv.symm) (finProdFinEquiv x)) +
          Ψ * F₃ ((balancedPhase M m ∘ finProdFinEquiv.symm) j -
            (balancedPhase M m ∘ finProdFinEquiv.symm) (finProdFinEquiv x))) =
      ∑ y : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
        (F₁ (balancedPhase M m y - balancedPhase M m x) +
          Ψ * F₂ (balancedPhase M m y - balancedPhase M m x) +
          Ψ * F₃ (balancedPhase M m y - balancedPhase M m x)) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun j ↦ by simp [globalCoupling_apply]
  rw [isPhaseLockedState_def, finProdFinEquiv.symm.forall_congr_left,
    finProdFinEquiv.symm.forall_congr_left]
  simp only [Equiv.symm_symm, averagedPhaseRHS_def, averagedIsoRHS_def, hsum_eq]

/-- Canonical `IsPhaseLockedState` realization of balanced $M$-cluster states on
$\mathrm{Fin}\,(M m)$ via `finProdFinEquiv`. -/
theorem isPhaseLockedState_balancedCluster {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi))
    (hdenom : (M : ℝ) * κ + ε * (balancedSigma M H₅ + balancedSigma M H₆) ≠ 0) :
    IsPhaseLockedState ω κ ε (globalCoupling (M * m)) H₁ H₂ H₃ H₄ H₅ H₆
      (balancedPhase M m ∘ finProdFinEquiv.symm) (fun _ ↦ balancedPsi M κ ε H₄ H₅ H₆)
      (balancedOmega M ω κ ε H₁ H₂ H₃ H₄ H₅ H₆) :=
  (isPhaseLockedState_balanced_iff M m ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ _ _).mpr
    (isBalancedClusterPhaseLocked hM hm ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ h1 h2 h3 h4 h5 h6 hdenom)

end BalancedClusterExistence

section BalancedClusterJacobian

/-- Intracluster diagonal coefficient $a^{(1)}$ of a balanced $M$-cluster state. -/
noncomputable def balancedA1 (M : ℕ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) : ℝ :=
  (balancedSigma M (deriv H₁) + Ψ * (balancedSigma M (deriv H₂) + balancedSigma M (deriv H₃))) / M

/-- Intracluster diagonal coefficient $a^{(2)} = -\sigma_2 / M$. -/
noncomputable def balancedA2 (M : ℕ) (H₂ : ℝ → ℝ) : ℝ := -(balancedSigma M H₂) / M

/-- Intracluster diagonal coefficient $a^{(3)}$ of a balanced $M$-cluster state. -/
noncomputable def balancedA3 (M : ℕ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) : ℝ :=
  (balancedSigma M (deriv H₄) + Ψ * (balancedSigma M (deriv H₅) + balancedSigma M (deriv H₆))) / M

/-- Intracluster diagonal coefficient $a^{(4)} = -\sigma_5 / M - \kappa / \varepsilon$. -/
noncomputable def balancedA4 (M : ℕ) (κ ε : ℝ) (H₅ : ℝ → ℝ) : ℝ :=
  -(balancedSigma M H₅) / M - κ / ε

/-- Intercluster coefficient $b_i^{(1)}$ of a balanced $M$-cluster state. -/
noncomputable def balancedB1 (M m : ℕ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) (i : Fin M) : ℝ :=
  (deriv H₁ (2 * Real.pi * (i : ℕ) / M) +
    Ψ * (deriv H₂ (2 * Real.pi * (i : ℕ) / M) + deriv H₃ (2 * Real.pi * (i : ℕ) / M))) / (M * m)

/-- Intercluster coefficient $b_i^{(2)} = H_3(2\pi i / M) / (M m)$. -/
noncomputable def balancedB2 (M m : ℕ) (H₃ : ℝ → ℝ) (i : Fin M) : ℝ :=
  H₃ (2 * Real.pi * (i : ℕ) / M) / (M * m)

/-- Intercluster coefficient $b_i^{(3)} = (H_4'(2\pi i / M) + \Psi (H_5' + H_6')) / (M m)$. -/
noncomputable def balancedB3 (M m : ℕ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (i : Fin M) : ℝ :=
  (deriv H₄ (2 * Real.pi * (i : ℕ) / M) +
    Ψ * (deriv H₅ (2 * Real.pi * (i : ℕ) / M) + deriv H₆ (2 * Real.pi * (i : ℕ) / M))) / (M * m)

/-- Intercluster coefficient $b_i^{(4)} = H_6(2\pi i / M) / (M m)$. -/
noncomputable def balancedB4 (M m : ℕ) (H₆ : ℝ → ℝ) (i : Fin M) : ℝ :=
  H₆ (2 * Real.pi * (i : ℕ) / M) / (M * m)

/-- Intracluster $2 \times 2$ stability matrix $\Lambda$ with entries $-\varepsilon a^{(p)}$. -/
noncomputable def balancedLambda (M : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -ε * balancedA1 M H₁ H₂ H₃ Ψ | 0, 1 => -ε * balancedA2 M H₂
    | 1, 0 => -ε * balancedA3 M H₄ H₅ H₆ Ψ | 1, 1 => -ε * balancedA4 M κ ε H₅

/-- Mode-$q$ intercluster block eigenvalue $\lambda_q^{(1)}$. -/
noncomputable def balancedModeLambda1 (M : ℕ) (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) : ℂ :=
  ((ε / M : ℝ) : ℂ) * ∑ k : Fin M,
    ((deriv H₁ (2 * Real.pi * (k : ℕ) / M) + Ψ * (deriv H₂ (2 * Real.pi * (k : ℕ) / M) +
      deriv H₃ (2 * Real.pi * (k : ℕ) / M)) : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * q / M) - 1)

/-- Mode-$q$ intercluster block eigenvalue $\lambda_q^{(2)}$. -/
noncomputable def balancedModeLambda2 (M : ℕ) (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (q : ℕ) : ℂ :=
  ((ε / M : ℝ) : ℂ) * ∑ k : Fin M,
    ((H₃ (2 * Real.pi * (k : ℕ) / M) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * q / M) +
      (H₂ (2 * Real.pi * (k : ℕ) / M) : ℂ))

/-- Mode-$q$ intercluster block eigenvalue $\lambda_q^{(3)}$. -/
noncomputable def balancedModeLambda3 (M : ℕ) (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) : ℂ :=
  ((ε / M : ℝ) : ℂ) * ∑ k : Fin M,
    ((deriv H₄ (2 * Real.pi * (k : ℕ) / M) + Ψ * (deriv H₅ (2 * Real.pi * (k : ℕ) / M) +
      deriv H₆ (2 * Real.pi * (k : ℕ) / M)) : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * q / M) - 1)

/-- Mode-$q$ intercluster block eigenvalue $\lambda_q^{(4)}$. -/
noncomputable def balancedModeLambda4 (M : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (q : ℕ) : ℂ :=
  ((ε / M : ℝ) : ℂ) * ∑ k : Fin M,
    ((H₆ (2 * Real.pi * (k : ℕ) / M) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * q / M) +
      (H₅ (2 * Real.pi * (k : ℕ) / M) : ℂ)) + (κ : ℂ)

/-- Intercluster $2 \times 2$ Fourier-mode stability matrix $\Lambda_q$. -/
noncomputable def balancedModeMatrix (M : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ : ℝ) (q : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => balancedModeLambda1 M ε H₁ H₂ H₃ Ψ q | 0, 1 => balancedModeLambda2 M ε H₂ H₃ q
    | 1, 0 => balancedModeLambda3 M ε H₄ H₅ H₆ Ψ q | 1, 1 => balancedModeLambda4 M κ ε H₅ H₆ q

/-- Upper-left $(M m) \times (M m)$ Jacobian block $\mathcal{H}^{(1)}$ of a balanced cluster. -/
noncomputable def balancedJacBlock1 (M m : ℕ) (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  let Φ := balancedPhase M m
  Matrix.of fun x y ↦ ε * ((1 : ℝ) / (M * m)) *
      (deriv H₁ (Φ y - Φ x) + Ψ * (deriv H₂ (Φ y - Φ x) + deriv H₃ (Φ y - Φ x))) -
    if x = y then ε * ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
      (deriv H₁ (Φ z - Φ x) + Ψ * (deriv H₂ (Φ z - Φ x) + deriv H₃ (Φ z - Φ x))) else 0

/-- Upper-right $(M m) \times (M m)$ Jacobian block $\mathcal{H}^{(2)}$ of a balanced cluster. -/
noncomputable def balancedJacBlock2 (M m : ℕ) (ε : ℝ) (H₂ H₃ : ℝ → ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  let Φ := balancedPhase M m
  Matrix.of fun x y ↦ ε * ((1 : ℝ) / (M * m)) * H₃ (Φ y - Φ x) +
    if x = y then ε * ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) * H₂ (Φ z - Φ x) else 0

/-- Lower-left $(M m) \times (M m)$ Jacobian block $\mathcal{H}^{(3)}$ of a balanced cluster. -/
noncomputable def balancedJacBlock3 (M m : ℕ) (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  let Φ := balancedPhase M m
  Matrix.of fun x y ↦ ε * ((1 : ℝ) / (M * m)) *
      (deriv H₄ (Φ y - Φ x) + Ψ * (deriv H₅ (Φ y - Φ x) + deriv H₆ (Φ y - Φ x))) -
    if x = y then ε * ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
      (deriv H₄ (Φ z - Φ x) + Ψ * (deriv H₅ (Φ z - Φ x) + deriv H₆ (Φ z - Φ x))) else 0

/-- Lower-right $(M m) \times (M m)$ Jacobian block $\mathcal{H}^{(4)}$ of a balanced cluster. -/
noncomputable def balancedJacBlock4 (M m : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  let Φ := balancedPhase M m
  Matrix.of fun x y ↦ ε * ((1 : ℝ) / (M * m)) * H₆ (Φ y - Φ x) +
    if x = y then κ + ε * ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) * H₅ (Φ z - Φ x) else 0

/-- Full $2(M m) \times 2(M m)$ block Jacobian $\mathcal{J}$ of a balanced $M$-cluster state. -/
noncomputable def balancedJacobian (M m : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    Matrix ((Fin M × Fin m) ⊕ (Fin M × Fin m)) ((Fin M × Fin m) ⊕ (Fin M × Fin m)) ℝ :=
  Matrix.fromBlocks (balancedJacBlock1 M m ε H₁ H₂ H₃ Ψ) (balancedJacBlock2 M m ε H₂ H₃)
    (balancedJacBlock3 M m ε H₄ H₅ H₆ Ψ) (balancedJacBlock4 M m κ ε H₅ H₆)

@[simp, grind =] theorem balancedLambda_apply (M : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ : ℝ) (i j : Fin 2) :
    balancedLambda M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ i j = match i, j with
      | 0, 0 => -ε * balancedA1 M H₁ H₂ H₃ Ψ | 0, 1 => -ε * balancedA2 M H₂
      | 1, 0 => -ε * balancedA3 M H₄ H₅ H₆ Ψ | 1, 1 => -ε * balancedA4 M κ ε H₅ := rfl

@[simp, grind =] theorem balancedModeMatrix_apply (M : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ : ℝ) (q : ℕ) (i j : Fin 2) :
    balancedModeMatrix M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q i j = match i, j with
      | 0, 0 => balancedModeLambda1 M ε H₁ H₂ H₃ Ψ q | 0, 1 => balancedModeLambda2 M ε H₂ H₃ q
      | 1, 0 => balancedModeLambda3 M ε H₄ H₅ H₆ Ψ q
      | 1, 1 => balancedModeLambda4 M κ ε H₅ H₆ q := rfl

theorem balancedJacobian_def (M m : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    balancedJacobian M m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ = Matrix.fromBlocks
      (balancedJacBlock1 M m ε H₁ H₂ H₃ Ψ) (balancedJacBlock2 M m ε H₂ H₃)
      (balancedJacBlock3 M m ε H₄ H₅ H₆ Ψ) (balancedJacBlock4 M m κ ε H₅ H₆) := rfl

/-- Equality of `balancedModeMatrix M` and `splayModeMatrix M`. -/
theorem balancedModeMatrix_eq_splayModeMatrix (M : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ : ℝ) (q : ℕ) :
    balancedModeMatrix M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q =
      splayModeMatrix M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q := rfl

/-- Reindexing `plJacobian` on $\mathrm{Fin}\,(M m)$ along
`Equiv.sumCongr finProdFinEquiv finProdFinEquiv` yields `balancedJacobian`. -/
theorem plJacobian_reindex_eq_balancedJacobian (M m : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) :
    Matrix.reindex (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).symm
        (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).symm
        (plJacobian κ ε (globalCoupling (M * m)) H₁ H₂ H₃ H₄ H₅ H₆
          (balancedPhase M m ∘ finProdFinEquiv.symm) (fun _ ↦ Ψ)) =
      balancedJacobian M m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ := by
  let Φ0 := balancedPhase M m ∘ finProdFinEquiv.symm
  have hsum_deriv (F₁ F₂ F₃ : ℝ → ℝ) (x : Fin M × Fin m) :
      ∑ k : Fin (M * m), globalCoupling (M * m) (finProdFinEquiv x) k *
        xiTheta F₁ F₂ F₃ Φ0 (fun _ ↦ Ψ) (finProdFinEquiv x) k =
      ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
        (deriv F₁ (balancedPhase M m z - balancedPhase M m x) +
          Ψ * (deriv F₂ (balancedPhase M m z - balancedPhase M m x) +
            deriv F₃ (balancedPhase M m z - balancedPhase M m x))) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ by
      simp only [Φ0, globalCoupling_apply, Nat.cast_mul, xiTheta_apply, Function.comp_apply,
        finProdFinEquiv.symm_apply_apply]; ring
  have hsum_val (F : ℝ → ℝ) (x : Fin M × Fin m) :
      ∑ k : Fin (M * m), globalCoupling (M * m) (finProdFinEquiv x) k *
        F (Φ0 k - Φ0 (finProdFinEquiv x)) =
      ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) * F (balancedPhase M m z - balancedPhase M m x) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ by
      simp only [Φ0, globalCoupling_apply, Nat.cast_mul, Function.comp_apply,
        finProdFinEquiv.symm_apply_apply]
  ext (x | x) (y | y)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, plJacobian_def, Matrix.fromBlocks_apply₁₁,
      jacBlock1_apply, finProdFinEquiv.apply_eq_iff_eq, balancedJacobian_def, balancedJacBlock1,
      Matrix.of_apply]
    change _ - (if x = y then ε * ∑ k, globalCoupling (M * m) _ k * xiTheta H₁ H₂ H₃ Φ0 _ _ k
      else 0) = _; rw [hsum_deriv H₁ H₂ H₃ x]
    simp only [globalCoupling_apply, Nat.cast_mul, xiTheta_apply, Function.comp_apply,
      finProdFinEquiv.symm_apply_apply]; ring
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, plJacobian_def, Matrix.fromBlocks_apply₁₂,
      jacBlock2_apply, finProdFinEquiv.apply_eq_iff_eq, balancedJacobian_def, balancedJacBlock2,
      Matrix.of_apply]
    change _ + (if x = y then ε * ∑ k, globalCoupling (M * m) _ k *
      H₂ (Φ0 k - Φ0 (finProdFinEquiv x)) else 0) = _; rw [hsum_val H₂ x]
    simp only [globalCoupling_apply, Nat.cast_mul, Function.comp_apply,
      finProdFinEquiv.symm_apply_apply]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, plJacobian_def, Matrix.fromBlocks_apply₂₁,
      jacBlock3_apply, finProdFinEquiv.apply_eq_iff_eq, balancedJacobian_def, balancedJacBlock3,
      Matrix.of_apply]
    have hxi : xiPsi H₄ H₅ H₆ Φ0 (fun _ ↦ Ψ) = xiTheta H₄ H₅ H₆ Φ0 (fun _ ↦ Ψ) := rfl
    change _ - (if x = y then ε * ∑ k, globalCoupling (M * m) _ k * xiPsi H₄ H₅ H₆ Φ0 _ _ k
      else 0) = _; rw [hxi, hsum_deriv H₄ H₅ H₆ x]
    simp only [globalCoupling_apply, Nat.cast_mul, xiTheta_apply, Φ0, Function.comp_apply,
      finProdFinEquiv.symm_apply_apply]; ring
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inr, plJacobian_def, Matrix.fromBlocks_apply₂₂,
      jacBlock4_apply, finProdFinEquiv.apply_eq_iff_eq, balancedJacobian_def, balancedJacBlock4,
      Matrix.of_apply]
    change _ + (if x = y then κ + ε * ∑ k, globalCoupling (M * m) _ k *
      H₅ (Φ0 k - Φ0 (finProdFinEquiv x)) else 0) = _; rw [hsum_val H₅ x]
    simp only [globalCoupling_apply, Nat.cast_mul, Function.comp_apply,
      finProdFinEquiv.symm_apply_apply]

private lemma balancedBlock_deriv_eq {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (ε : ℝ)
    (F₁ F₂ F₃ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic F₁ (2 * Real.pi)) (h2 : Function.Periodic F₂ (2 * Real.pi))
    (h3 : Function.Periodic F₃ (2 * Real.pi)) :
    (let Φ := balancedPhase M m; Matrix.of fun x y : Fin M × Fin m ↦
      ε * ((1 : ℝ) / (M * m)) *
        (deriv F₁ (Φ y - Φ x) + Ψ * (deriv F₂ (Φ y - Φ x) + deriv F₃ (Φ y - Φ x))) -
      if x = y then ε * ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
        (deriv F₁ (Φ z - Φ x) + Ψ * (deriv F₂ (Φ z - Φ x) + deriv F₃ (Φ z - Φ x))) else 0) =
      ε • (Matrix.rowCirculant (fun i : Fin M ↦
          (deriv F₁ (2 * Real.pi * (i : ℕ) / M) +
            Ψ * (deriv F₂ (2 * Real.pi * (i : ℕ) / M) +
              deriv F₃ (2 * Real.pi * (i : ℕ) / M))) / (M * m)) ⊗ₖ
        Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) -
        ((balancedSigma M (deriv F₁) +
          Ψ * (balancedSigma M (deriv F₂) + balancedSigma M (deriv F₃))) / M) •
          (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 := periodic_deriv_twoPi h1; have hd2 := periodic_deriv_twoPi h2
  have hd3 := periodic_deriv_twoPi h3
  ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
  simp only [Matrix.of_apply, balancedPhase_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.kronecker_apply, Matrix.rowCirculant_apply, Matrix.one_apply, smul_eq_mul, mul_one]
  rw [periodic_balanced_sub hM hd1 c₁ c₂, periodic_balanced_sub hM hd2 c₁ c₂,
    periodic_balanced_sub hM hd3 c₁ c₂]
  have hsum : ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
        (deriv F₁ (2 * Real.pi * (z.1 : ℕ) / M - 2 * Real.pi * (c₁ : ℕ) / M) +
          Ψ * (deriv F₂ (2 * Real.pi * (z.1 : ℕ) / M - 2 * Real.pi * (c₁ : ℕ) / M) +
            deriv F₃ (2 * Real.pi * (z.1 : ℕ) / M - 2 * Real.pi * (c₁ : ℕ) / M))) =
      (balancedSigma M (deriv F₁) +
        Ψ * (balancedSigma M (deriv F₂) + balancedSigma M (deriv F₃))) / M := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib,
      sum_balanced_sub hM hd1 c₁, sum_balanced_sub hM hd2 c₁, sum_balanced_sub hM hd3 c₁]
    field_simp [hM0, hm0]
  rw [hsum]; by_cases hxy : (c₁, r₁) = (c₂, r₂) <;> simp [hxy] <;> ring

private lemma balancedBlock_val_eq {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (c₀ ε : ℝ)
    (F₂ F₃ : ℝ → ℝ)
    (h2 : Function.Periodic F₂ (2 * Real.pi)) (h3 : Function.Periodic F₃ (2 * Real.pi)) :
    (let Φ := balancedPhase M m; Matrix.of fun x y : Fin M × Fin m ↦
      ε * ((1 : ℝ) / (M * m)) * F₃ (Φ y - Φ x) +
      if x = y then c₀ + ε * ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) * F₂ (Φ z - Φ x) else 0) =
      ε • (Matrix.rowCirculant (fun i : Fin M ↦ F₃ (2 * Real.pi * (i : ℕ) / M) / (M * m)) ⊗ₖ
        Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) +
        (balancedSigma M F₂ / M) • (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ)) +
        c₀ • (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
  simp only [Matrix.of_apply, balancedPhase_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, Matrix.rowCirculant_apply, Matrix.one_apply, smul_eq_mul, mul_one]
  rw [periodic_balanced_sub hM h3 c₁ c₂]
  have hsum : ∑ z : Fin M × Fin m, ((1 : ℝ) / (M * m)) *
      F₂ (2 * Real.pi * (z.1 : ℕ) / M - 2 * Real.pi * (c₁ : ℕ) / M) = balancedSigma M F₂ / M := by
    rw [← Finset.mul_sum, sum_balanced_sub hM h2 c₁]; field_simp [hM0, hm0]
  rw [hsum]; by_cases hxy : (c₁, r₁) = (c₂, r₂) <;> simp [hxy] <;> ring

/-- Block-circulant Kronecker decomposition of $\mathcal{H}^{(1)}$ for a balanced cluster. -/
theorem jacBlock1_balanced {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (ε : ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) :
    balancedJacBlock1 M m ε H₁ H₂ H₃ Ψ =
      ε • (Matrix.rowCirculant (balancedB1 M m H₁ H₂ H₃ Ψ) ⊗ₖ
        Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) -
        balancedA1 M H₁ H₂ H₃ Ψ • (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ)) :=
  balancedBlock_deriv_eq hM hm ε H₁ H₂ H₃ Ψ h1 h2 h3

/-- Block-circulant Kronecker decomposition of $\mathcal{H}^{(2)}$ for a balanced cluster. -/
theorem jacBlock2_balanced {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (ε : ℝ) (H₂ H₃ : ℝ → ℝ)
    (h2 : Function.Periodic H₂ (2 * Real.pi)) (h3 : Function.Periodic H₃ (2 * Real.pi)) :
    balancedJacBlock2 M m ε H₂ H₃ =
      ε • (Matrix.rowCirculant (balancedB2 M m H₃) ⊗ₖ Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) -
        balancedA2 M H₂ • (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ)) := by
  have h := balancedBlock_val_eq hM hm 0 ε H₂ H₃ h2 h3
  simp only [zero_add, zero_smul, add_zero] at h
  rw [show balancedJacBlock2 M m ε H₂ H₃ = _ from h]; ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.kronecker_apply,
    Matrix.rowCirculant_apply, Matrix.of_apply, balancedA2, balancedB2, smul_eq_mul]; ring

/-- Block-circulant Kronecker decomposition of $\mathcal{H}^{(3)}$ for a balanced cluster. -/
theorem jacBlock3_balanced {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (ε : ℝ)
    (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (h4 : Function.Periodic H₄ (2 * Real.pi)) (h5 : Function.Periodic H₅ (2 * Real.pi))
    (h6 : Function.Periodic H₆ (2 * Real.pi)) :
    balancedJacBlock3 M m ε H₄ H₅ H₆ Ψ =
      ε • (Matrix.rowCirculant (balancedB3 M m H₄ H₅ H₆ Ψ) ⊗ₖ
        Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) -
        balancedA3 M H₄ H₅ H₆ Ψ • (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ)) :=
  balancedBlock_deriv_eq hM hm ε H₄ H₅ H₆ Ψ h4 h5 h6

/-- Block-circulant Kronecker decomposition of $\mathcal{H}^{(4)}$ when $\varepsilon \ne 0$. -/
theorem jacBlock4_balanced {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (κ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (H₅ H₆ : ℝ → ℝ)
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi)) :
    balancedJacBlock4 M m κ ε H₅ H₆ =
      ε • (Matrix.rowCirculant (balancedB4 M m H₆) ⊗ₖ Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) -
        balancedA4 M κ ε H₅ • (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ)) := by
  rw [show balancedJacBlock4 M m κ ε H₅ H₆ = _ from balancedBlock_val_eq hM hm κ ε H₅ H₆ h5 h6]
  ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.kronecker_apply,
    Matrix.rowCirculant_apply, Matrix.of_apply, balancedA4, balancedB4, smul_eq_mul]
  field_simp [hε]; ring

private lemma det_kronecker_allOnes_add_kronecker_one_gen {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {m : ℕ} (hm : 1 ≤ m) (P Q : Matrix n n R) :
    (P ⊗ₖ Matrix.of (fun _ _ : Fin m ↦ (1 : R)) +
        Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)).det =
      Q.det ^ (m - 1) * (Q + (m : R) • P).det := by
  cases m with
  | zero => omega
  | succ k =>
    let E : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun r s ↦ if r ≠ 0 ∧ s = 0 then 1 else 0
    have hE_sq : E * E = 0 := by
      ext r s; simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by by_cases ht : t = 0 <;> simp [ht]
    have hL_mul : (1 - E) * (1 + E) = 1 := by
      rw [sub_mul, one_mul, mul_add, mul_one, hE_sq]; abel
    have hL_ones : (1 - E) * Matrix.of (fun _ _ : Fin (k + 1) ↦ (1 : R)) * (1 + E) =
        Matrix.of fun r s ↦ if r = 0 then (if s = 0 then ((k + 1 : ℕ) : R) else 1) else 0 := by
      have hleft : (1 - E) * Matrix.of (fun _ _ : Fin (k + 1) ↦ (1 : R)) =
          Matrix.of fun r _ ↦ if r = 0 then 1 else 0 := by
        ext r s; rw [Matrix.sub_mul, Matrix.one_mul]
        by_cases hr : r = 0 <;> simp [E, Matrix.mul_apply, hr]
      rw [hleft, Matrix.mul_add, Matrix.mul_one]; ext r s
      by_cases hr : r = 0
      · subst hr
        by_cases hs : s = 0
        · subst hs
          simp only [Matrix.add_apply, Matrix.of_apply, ↓reduceIte, Matrix.mul_apply, E,
            and_true, one_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
          have hconst : ∀ u ∈ Finset.univ.erase (0 : Fin (k + 1)),
              (if u ≠ 0 then (1 : R) else 0) = 1 :=
            fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one]
          ring
        · simp [E, Matrix.mul_apply, hs]
      · simp [E, Matrix.mul_apply, hr]
    let U : Matrix (n × Fin (k + 1)) (n × Fin (k + 1)) R := (1 : Matrix n n R) ⊗ₖ (1 - E)
    let Uinv : Matrix (n × Fin (k + 1)) (n × Fin (k + 1)) R := (1 : Matrix n n R) ⊗ₖ (1 + E)
    have hU_mul : U * Uinv = 1 := by
      dsimp only [U, Uinv]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hL_mul, Matrix.one_kronecker_one]
    let M := P ⊗ₖ Matrix.of (fun _ _ : Fin (k + 1) ↦ (1 : R)) +
      Q ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    have hdetM : M.det = (U * M * Uinv).det := by
      have hU_det : U.det * Uinv.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
      calc M.det = (U.det * Uinv.det) * M.det := by rw [hU_det, one_mul]
        _ = (U * M * Uinv).det := by rw [Matrix.det_mul, Matrix.det_mul]; ring
    have hUMU : U * M * Uinv =
        P ⊗ₖ Matrix.of (fun r s : Fin (k + 1) ↦
          if r = 0 then (if s = 0 then ((k + 1 : ℕ) : R) else 1) else 0) +
        Q ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) := by
      dsimp only [U, M, Uinv]
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hL_mul, hL_ones]
    let e : n × Fin (k + 1) ≃ n ⊕ (n × Fin k) :=
      { toFun := fun ⟨i, r⟩ ↦
          if hr : r = 0 then Sum.inl i else Sum.inr (i, ⟨(r : ℕ) - 1, by omega⟩)
        invFun := Sum.elim (fun i ↦ (i, 0)) (fun ⟨i, t⟩ ↦ (i, t.succ))
        left_inv := fun ⟨i, r⟩ ↦ by
          by_cases hr : r = 0
          · subst hr; rfl
          · simp only [hr, ↓reduceDIte, Sum.elim_inr, Prod.mk.injEq, true_and]
            have : 0 < (r : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr); ext; simp; omega
        right_inv := fun s ↦ by rcases s with i | ⟨i, t⟩ <;> simp [Fin.succ_ne_zero] }
    let Rmat := Matrix.reindex e e (U * M * Uinv)
    have hre : Rmat = Matrix.fromBlocks (Q + ((k + 1 : ℕ) : R) • P) Rmat.toBlocks₁₂ 0
        (Matrix.blockDiagonal (fun _ : Fin k ↦ Q)) := by
      ext (i | ⟨i, t₁⟩) (j | ⟨j, t₂⟩)
      · simp [Rmat, hUMU, e, mul_comm, add_comm]
      · rfl
      · simp [Rmat, hUMU, e, Fin.succ_ne_zero]
      · by_cases ht : t₁ = t₂ <;>
          simp [Rmat, hUMU, e, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, ht]
    rw [hdetM, ← Matrix.det_reindex_self e]; change Rmat.det = _
    rw [hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal]; simp [mul_comm]

/-- Characteristic determinant factorization for balanced $M$-cluster states ($N = M m$):
$\det(\mathcal{J}_{\mathbb{C}} - \mu I_{2 M m}) = \det(\Lambda_{\mathbb{C}} - \mu I_2)^{M(m - 1)}
\prod_{q=0}^{M-1} \det(\Lambda_q - \mu I_2)$. -/
theorem det_balancedJacobian_sub_smul_one {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (κ : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi))
    (μ : ℂ) :
    ((balancedJacobian M m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det =
      ((balancedLambda M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det ^
          (M * (m - 1)) *
        ∏ q : Fin M, (balancedModeMatrix M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q - μ • 1).det := by
  have : NeZero M := ⟨by omega⟩
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  let Λμ := (balancedLambda M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1
  let P : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ := Matrix.fromBlocks
    (Matrix.rowCirculant fun k ↦ (ε : ℂ) * (balancedB1 M m H₁ H₂ H₃ Ψ k : ℂ))
    (Matrix.rowCirculant fun k ↦ (ε : ℂ) * (balancedB2 M m H₃ k : ℂ))
    (Matrix.rowCirculant fun k ↦ (ε : ℂ) * (balancedB3 M m H₄ H₅ H₆ Ψ k : ℂ))
    (Matrix.rowCirculant fun k ↦ (ε : ℂ) * (balancedB4 M m H₆ k : ℂ))
  let Q : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ := Matrix.fromBlocks
    (Λμ 0 0 • (1 : Matrix (Fin M) (Fin M) ℂ)) (Λμ 0 1 • 1) (Λμ 1 0 • 1) (Λμ 1 1 • 1)
  let e : (Fin M × Fin m) ⊕ (Fin M × Fin m) ≃ (Fin M ⊕ Fin M) × Fin m :=
    { toFun := Sum.elim (fun ⟨c, r⟩ ↦ (Sum.inl c, r)) (fun ⟨c, r⟩ ↦ (Sum.inr c, r))
      invFun := fun ⟨u, r⟩ ↦ Sum.recOn u (fun c ↦ Sum.inl (c, r)) (fun c ↦ Sum.inr (c, r))
      left_inv := fun s ↦ by rcases s with ⟨c, r⟩ | ⟨c, r⟩ <;> rfl
      right_inv := fun ⟨u, r⟩ ↦ by rcases u with c | c <;> rfl }
  have hre : Matrix.reindex e e
      ((balancedJacobian M m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1) =
      P ⊗ₖ Matrix.of (fun _ _ : Fin m ↦ (1 : ℂ)) + Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [balancedJacobian_def, jacBlock1_balanced hM hm ε H₁ H₂ H₃ Ψ h1 h2 h3,
      jacBlock2_balanced hM hm ε H₂ H₃ h2 h3, jacBlock3_balanced hM hm ε H₄ H₅ H₆ Ψ h4 h5 h6,
      jacBlock4_balanced hM hm κ hε H₅ H₆ h5 h6]
    ext ⟨u, r₁⟩ ⟨v, r₂⟩
    rcases u with c₁ | c₁ <;> rcases v with c₂ | c₂ <;>
      by_cases hc : c₁ = c₂ <;> by_cases hr : r₁ = r₂ <;>
      simp [e, P, Q, Λμ, balancedLambda_apply, hc, hr] <;> ring
  have hQ_det : Q.det = Λμ.det ^ M := by
    have hcomm : Commute (Λμ 1 0 • (1 : Matrix (Fin M) (Fin M) ℂ)) (Λμ 1 1 • 1) := by
      rw [Commute, SemiconjBy]; ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [Matrix.det_fromBlocks_of_commute_bottom hcomm]
    have hblk : (Λμ 0 0 • (1 : Matrix (Fin M) (Fin M) ℂ)) * (Λμ 1 1 • 1) -
        (Λμ 0 1 • 1) * (Λμ 1 0 • 1) = Λμ.det • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      rw [Matrix.det_fin_two]; ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [hblk, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hsplay : Q + (m : ℂ) • P =
      (plJacobian κ ε (globalCoupling M) H₁ H₂ H₃ H₄ H₅ H₆
        (splayPhase M) (fun _ ↦ Ψ)).map Complex.ofReal - μ • 1 := by
    have hmap : (plJacobian κ ε (globalCoupling M) H₁ H₂ H₃ H₄ H₅ H₆
          (splayPhase M) (fun _ ↦ Ψ)).map Complex.ofReal =
        Matrix.fromBlocks
          ((Matrix.rowCirculant (splayBlock1Row M ε H₁ H₂ H₃ Ψ)).map Complex.ofReal)
          ((Matrix.rowCirculant (splayBlock2Row M ε H₂ H₃)).map Complex.ofReal)
          ((Matrix.rowCirculant (splayBlock3Row M ε H₄ H₅ H₆ Ψ)).map Complex.ofReal)
          ((Matrix.rowCirculant (splayBlock4Row M κ ε H₅ H₆)).map Complex.ofReal) := by
      rw [plJacobian_def, jacBlock1_splay_eq_rowCirculant ε H₁ H₂ H₃ Ψ h1 h2 h3,
        jacBlock2_splay_eq_rowCirculant ε H₂ H₃ h2 h3,
        jacBlock3_splay_eq_rowCirculant ε H₄ H₅ H₆ Ψ h4 h5 h6,
        jacBlock4_splay_eq_rowCirculant κ ε H₅ H₆ h5 h6]
      ext (i | i) (j | j) <;> rfl
    rw [hmap, fromBlocks_sub_smul_one]; ext (c₁ | c₁) (c₂ | c₂)
    · by_cases hc : c₁ = c₂
      · subst hc; simp [Q, P, Λμ, balancedLambda_apply, balancedA1, balancedB1,
          splayBlock1Row_def, splayPhase_apply, balancedSigma_eq_splayBeta]
        field_simp [hM0, hm0]; ring
      · simp [Q, P, balancedB1, splayBlock1Row_def, splayPhase_apply, hc,
          sub_ne_zero.mpr (Ne.symm hc)]; field_simp [hM0, hm0]
    · by_cases hc : c₁ = c₂
      · subst hc; simp [Q, P, Λμ, balancedLambda_apply, balancedA2, balancedB2,
          splayBlock2Row_def, splayPhase_apply, balancedSigma_eq_splayBeta]
        field_simp [hM0, hm0]; ring
      · simp [Q, P, balancedB2, splayBlock2Row_def, splayPhase_apply, hc,
          sub_ne_zero.mpr (Ne.symm hc)]; field_simp [hM0, hm0]
    · by_cases hc : c₁ = c₂
      · subst hc; simp [Q, P, Λμ, balancedLambda_apply, balancedA3, balancedB3,
          splayBlock3Row_def, splayPhase_apply, balancedSigma_eq_splayBeta]
        field_simp [hM0, hm0]; ring
      · simp [Q, P, balancedB3, splayBlock3Row_def, splayPhase_apply, hc,
          sub_ne_zero.mpr (Ne.symm hc)]; field_simp [hM0, hm0]
    · by_cases hc : c₁ = c₂
      · subst hc; simp [Q, P, Λμ, balancedLambda_apply, balancedA4, balancedB4,
          splayBlock4Row_def, splayPhase_apply, balancedSigma_eq_splayBeta]
        field_simp [hM0, hm0, hεC]; ring
      · simp [Q, P, balancedB4, splayBlock4Row_def, splayPhase_apply, hc,
          sub_ne_zero.mpr (Ne.symm hc)]; field_simp [hM0, hm0]
  rw [← Matrix.det_reindex_self e, hre, det_kronecker_allOnes_add_kronecker_one_gen hm P Q,
    hQ_det, ← pow_mul, hsplay,
    det_plJacobian_splay_sub_smul_one hM κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ h1 h2 h3 h4 h5 h6 μ]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun q _ ↦ by
    rw [balancedModeMatrix_eq_splayModeMatrix, Matrix.det_fin_two]; simp)

/-- Characteristic determinant factorization for `plJacobian` on $\mathrm{Fin}\,(M m)$ at a
balanced $M$-cluster state. -/
theorem det_plJacobian_balancedCluster_sub_smul_one {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (κ : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi)) (μ : ℂ) :
    ((plJacobian κ ε (globalCoupling (M * m)) H₁ H₂ H₃ H₄ H₅ H₆
        (balancedPhase M m ∘ finProdFinEquiv.symm) (fun _ ↦ Ψ)).map Complex.ofReal - μ • 1).det =
      ((balancedLambda M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det ^
          (M * (m - 1)) *
        ∏ q : Fin M, (balancedModeMatrix M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q - μ • 1).det := by
  let e := (Equiv.sumCongr (@finProdFinEquiv M m) (@finProdFinEquiv M m)).symm
  rw [← Matrix.det_reindex_self e]
  have hre : Matrix.reindex e e
      ((plJacobian κ ε (globalCoupling (M * m)) H₁ H₂ H₃ H₄ H₅ H₆
          (balancedPhase M m ∘ finProdFinEquiv.symm) (fun _ ↦ Ψ)).map Complex.ofReal - μ • 1) =
      (balancedJacobian M m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1 := by
    rw [← plJacobian_reindex_eq_balancedJacobian]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [e, hij]
  rw [hre]
  exact det_balancedJacobian_sub_smul_one hM hm κ hε H₁ H₂ H₃ H₄ H₅ H₆ Ψ h1 h2 h3 h4 h5 h6 μ

/-- Splay-state specialization ($m = 1$) of balanced $M$-cluster states. -/
theorem det_balancedJacobian_splay_case {M : ℕ} (hM : 1 ≤ M) (κ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi)) (μ : ℂ) :
    ((balancedJacobian M 1 κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det =
      ∏ q : Fin M, (splayModeMatrix M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q - μ • 1).det ∧
    ((balancedJacobian M 1 κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det =
      ((plJacobian κ ε (globalCoupling M) H₁ H₂ H₃ H₄ H₅ H₆
        (splayPhase M) (fun _ ↦ Ψ)).map Complex.ofReal - μ • 1).det := by
  have hdet1 : ((balancedJacobian M 1 κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det =
      ∏ q : Fin M, (splayModeMatrix M κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ q - μ • 1).det := by
    rw [det_balancedJacobian_sub_smul_one hM (le_refl 1) κ hε H₁ H₂ H₃ H₄ H₅ H₆ Ψ
      h1 h2 h3 h4 h5 h6 μ]; simp [balancedModeMatrix_eq_splayModeMatrix]
  refine ⟨hdet1, ?_⟩
  rw [hdet1, det_plJacobian_splay_sub_smul_one hM κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ h1 h2 h3 h4 h5 h6 μ]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [Matrix.det_fin_two]; simp

/-- Full-synchrony specialization ($M = 1$) of balanced $M$-cluster states. -/
theorem det_balancedJacobian_sync_case {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi)) (μ : ℂ) :
    balancedLambda 1 κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ = syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ ∧
    ((balancedJacobian 1 m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det =
      (-μ) * ((κ + ε * (H₅ 0 + H₆ 0) : ℝ) - μ) *
        ((syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det ^ (m - 1) ∧
    ((balancedJacobian 1 m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det =
      ((plJacobian κ ε (globalCoupling m) H₁ H₂ H₃ H₄ H₅ H₆ 0 (fun _ ↦ Ψ)).map
        Complex.ofReal - μ • 1).det := by
  have hLam : balancedLambda 1 κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ =
      syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [balancedLambda_apply, balancedA1, balancedA2,
      balancedA3, balancedA4, balancedSigma_def]
    field_simp [hε]; ring
  have hdet : ((balancedJacobian 1 m κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det =
      (-μ) * ((κ + ε * (H₅ 0 + H₆ 0) : ℝ) - μ) *
        ((syncReducedMatrix κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ).map Complex.ofReal - μ • 1).det ^
          (m - 1) := by
    rw [det_balancedJacobian_sub_smul_one (le_refl 1) hm κ hε H₁ H₂ H₃ H₄ H₅ H₆ Ψ
      h1 h2 h3 h4 h5 h6 μ, one_mul, Fin.prod_univ_one, hLam]
    have hmode0 : (balancedModeMatrix 1 κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ (0 : Fin 1) - μ • 1).det =
        (-μ) * ((κ + ε * (H₅ 0 + H₆ 0) : ℝ) - μ) := by
      rw [balancedModeMatrix_eq_splayModeMatrix, Fin.val_zero,
        det_splayModeMatrix_zero_sub_smul_one]; simp [splayBeta_def]
    rw [hmode0]; ring
  exact ⟨hLam, hdet,
    hdet.trans (det_plJacobian_sync_global_complex hm κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ μ).symm⟩

end BalancedClusterJacobian

section BalancedClusterErrata

/-- Stuart–Landau / MF-CGLE oscillator counterexample ($H_1 = \sin$, $H_2 = 0$, $H_3 = \sin$,
$H_4(\chi) = \cos \chi - 1$, $H_5 = -1$, $H_6 = \cos$) at $M = 4, m = 2, \omega = 1 > 0,
\kappa = -2 < 0, \varepsilon = 1 / 2 > 0$: the balanced cluster state satisfies
`IsPhaseLockedState` with $\Psi = -1 / 5 \ne 0$, and at cluster $i = 1$ ($2\pi i / M = \pi / 2$)
the printed $H_5' + H_5'$ expression disagrees with `balancedB3`. -/
theorem counterexample_balanced_b3_typo :
    let H₁ : ℝ → ℝ := Real.sin; let H₂ : ℝ → ℝ := 0; let H₃ : ℝ → ℝ := Real.sin
    let H₄ : ℝ → ℝ := fun χ ↦ Real.cos χ - 1; let H₅ : ℝ → ℝ := fun _ ↦ -1
    let H₆ : ℝ → ℝ := Real.cos
    let M : ℕ := 4; let m : ℕ := 2; let ω : ℝ := 1; let κ : ℝ := -2; let ε : ℝ := 1 / 2
    let Ψ : ℝ := balancedPsi M κ ε H₄ H₅ H₆
    let Ω : ℝ := balancedOmega M ω κ ε H₁ H₂ H₃ H₄ H₅ H₆
    let b3Printed : Fin M → ℝ := fun i ↦
      (deriv H₄ (2 * Real.pi * (i : ℕ) / M) +
        Ψ * (deriv H₅ (2 * Real.pi * (i : ℕ) / M) + deriv H₅ (2 * Real.pi * (i : ℕ) / M))) /
        (M * m)
    2 ≤ M ∧ 2 ≤ m ∧ 0 < ω ∧ κ < 0 ∧ 0 < ε ∧
      Function.Periodic H₁ (2 * Real.pi) ∧ Function.Periodic H₂ (2 * Real.pi) ∧
      Function.Periodic H₃ (2 * Real.pi) ∧ Function.Periodic H₄ (2 * Real.pi) ∧
      Function.Periodic H₅ (2 * Real.pi) ∧ Function.Periodic H₆ (2 * Real.pi) ∧
      IsPhaseLockedState ω κ ε (globalCoupling (M * m)) H₁ H₂ H₃ H₄ H₅ H₆
        (balancedPhase M m ∘ finProdFinEquiv.symm) (fun _ ↦ Ψ) Ω ∧
      Ψ ≠ 0 ∧ b3Printed (1 : Fin 4) ≠ balancedB3 M m H₄ H₅ H₆ Ψ (1 : Fin 4) := by
  let H₄ : ℝ → ℝ := fun χ ↦ Real.cos χ - 1; let H₅ : ℝ → ℝ := fun _ ↦ -1
  have hper4 : Function.Periodic H₄ (2 * Real.pi) := fun χ ↦ by simp [H₄, Real.cos_periodic χ]
  have hcos3 : Real.cos (2 * Real.pi * 3 / 4) = 0 := by
    rw [show (2 * Real.pi * 3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsig6 : balancedSigma 4 Real.cos = 0 := by
    rw [balancedSigma_def, Fin.sum_univ_four]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Fin.val_one,
      Nat.cast_one, mul_one, show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Fin.val_two, show (2 * Real.pi * 2 / 4 : ℝ) = Real.pi by ring,
      Real.cos_pi, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, hcos3]
    norm_num
  have hsig4 : balancedSigma 4 H₄ = -4 := by
    rw [balancedSigma_def]; simp only [H₄, Finset.sum_sub_distrib, ← balancedSigma_def, hsig6]
    norm_num
  have hsig5 : balancedSigma 4 H₅ = -4 := by
    rw [balancedSigma_def, Fin.sum_univ_four]; simp [H₅]; norm_num
  have hden : (4 : ℝ) * (-2) + (1 / 2) * (balancedSigma 4 H₅ + balancedSigma 4 Real.cos) ≠ 0 := by
    rw [hsig5, hsig6]; norm_num
  have hΨ : balancedPsi 4 (-2) (1 / 2) H₄ H₅ Real.cos = -1 / 5 := by
    rw [balancedPsi_def, hsig4, hsig5, hsig6]; norm_num
  have hd4 : deriv H₄ (Real.pi / 2) = -1 := by
    have h := ((Real.hasDerivAt_cos (Real.pi / 2)).fun_sub
      (hasDerivAt_const (Real.pi / 2) (1 : ℝ))).deriv
    rwa [Real.sin_pi_div_two, sub_zero] at h
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, Real.sin_periodic,
    fun _ ↦ rfl, Real.sin_periodic, hper4, fun _ ↦ rfl, Real.cos_periodic,
    isPhaseLockedState_balancedCluster (by decide) (by decide) 1 (-2) (1 / 2) Real.sin 0 Real.sin
      H₄ H₅ Real.cos Real.sin_periodic (fun _ ↦ rfl) Real.sin_periodic hper4 (fun _ ↦ rfl)
      Real.cos_periodic hden,
    by rw [hΨ]; norm_num, ?_⟩
  change (deriv H₄ (2 * Real.pi * ((1 : Fin 4) : ℕ) / 4) +
      balancedPsi 4 (-2) (1 / 2) H₄ H₅ Real.cos *
        (deriv H₅ (2 * Real.pi * ((1 : Fin 4) : ℕ) / 4) +
          deriv H₅ (2 * Real.pi * ((1 : Fin 4) : ℕ) / 4))) / (4 * 2) ≠
    balancedB3 4 2 H₄ H₅ Real.cos (balancedPsi 4 (-2) (1 / 2) H₄ H₅ Real.cos) (1 : Fin 4)
  rw [balancedB3, hΨ]
  simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
    show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring, hd4, H₅, deriv_const, Real.deriv_cos,
    Real.sin_pi_div_two]
  norm_num

end BalancedClusterErrata

end Papers.arxiv_2310_02725
