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
public import Papers.arxiv_2310_02725.PhaseLockedExistence

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Two-Cluster Phase-Locked States, Scalar Reduction, and Block Jacobian Factorization

Existence, closed-form isostable elimination, $2\pi$-periodic scalar phase-difference reduction,
and block Jacobian determinant factorization for unbalanced two-cluster `1:1` phase-locked states
($N = N_A + N_B$ globally coupled oscillators) in Nicks, Allen, and Coombes, *Insights into
oscillator network dynamics using a phase-isostable framework* (`arXiv:2310.02725v1`).

## Main declarations

- `Papers.«arxiv-2310.02725».IsTwoClusterExistence`, `twoClusterPhase`, `twoClusterIso`,
  `isTwoClusterExistence_iff_isPhaseLockedState`, `isTwoClusterExistence_sync`: locking equations,
  `IsPhaseLockedState` bridge, and universal synchronous solution.
- `Papers.«arxiv-2310.02725».twoClusterIsoMatrix`, `twoClusterIsoRHS`, `twoClusterPsiA`,
  `twoClusterPsiB`, `twoCluster_iso_eq_iff_mulVec`, `twoCluster_iso_solve_iff`,
  `twoClusterChiResidual`, `periodic_twoClusterChiResidual`, `twoClusterChiResidual_eq_zero_iff`:
  closed-form $2 \times 2$ solve for $(\Psi_A(\chi), \Psi_B(\chi))$ and $2\pi$-periodic scalar
  reduction for $\chi$.
- `Papers.«arxiv-2310.02725».twoClusterA` .. `twoClusterD`, `twoClusterSA`, `twoClusterSB`,
  `twoClusterJM`, `twoClusterJacBlock1` .. `twoClusterJacBlock4`, `twoClusterJacobian`,
  `plJacobian_reindex_eq_twoClusterJacobian`, `twoClusterJacBlock1_eq` ..
  `twoClusterJacBlock4_eq`, `det_add_mul_mul_of_isUnit`,
  `det_kronecker_allOnes_add_kronecker_one`, `det_twoClusterJacobian_sub_smul_one`,
  `det_plJacobian_twoCluster_sub_smul_one`: Jacobian blocks, `plJacobian` bridge, and
  characteristic determinant factorization.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`),
`\label{sec:twoclusters}` (lines 506–542) and `\label{sec:AppendixB}` (lines 970–1011).

## Formalization notes

- **Swapped entries $s^A_3, s^B_1$ in $\mathcal{S}^A, \mathcal{S}^B$** (`\label{sec:AppendixB}`,
  lines 979–980 of `arXiv:2310.02725v1`): swaps $-N_A a_3 - N_B b_3$ and $-N_A c_1 - N_B d_1$
  (`twoClusterSA`, `twoClusterSB`, `counterexample_twoCluster_SA_SB_swap` in
  `TwoClusterStability`).
- **Off-diagonal block weights in `\label{eq:Jtwoclust}`** (line 541 vs. `\label{eq:intercluter}`,
  line 1003 of `arXiv:2310.02725v1`): prints $N_A \mathcal{B}, N_B \mathcal{C}$ in place of
  $N_B \mathcal{B}, N_A \mathcal{C}$ (`twoClusterJM`, `counterexample_twoCluster_JM_eq34_swap` in
  `TwoClusterStability`).
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open scoped BigOperators Kronecker Matrix

section TwoClusterExistence

/-- Algebraic existence equations for a two-cluster `1:1` phase-locked state ($N_A, N_B$). -/
def IsTwoClusterExistence (N_A N_B : ℕ) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ω χ Ψ_A Ψ_B : ℝ) : Prop :=
  let N : ℝ := (N_A + N_B : ℕ)
  Ω = ω + (ε / N) *
    (N_A * (H₁ 0 + Ψ_A * (H₂ 0 + H₃ 0)) + N_B * (H₁ χ + Ψ_A * H₂ χ + Ψ_B * H₃ χ)) ∧
  0 = κ * Ψ_A + (ε / N) *
    (N_A * (H₄ 0 + Ψ_A * (H₅ 0 + H₆ 0)) + N_B * (H₄ χ + Ψ_A * H₅ χ + Ψ_B * H₆ χ)) ∧
  Ω = ω + (ε / N) *
    (N_A * (H₁ (-χ) + Ψ_B * H₂ (-χ) + Ψ_A * H₃ (-χ)) + N_B * (H₁ 0 + Ψ_B * (H₂ 0 + H₃ 0))) ∧
  0 = κ * Ψ_B + (ε / N) *
    (N_A * (H₄ (-χ) + Ψ_B * H₅ (-χ) + Ψ_A * H₆ (-χ)) + N_B * (H₄ 0 + Ψ_B * (H₅ 0 + H₆ 0)))
theorem isTwoClusterExistence_def (N_A N_B : ℕ) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ω χ Ψ_A Ψ_B : ℝ) :
    IsTwoClusterExistence N_A N_B ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ω χ Ψ_A Ψ_B ↔
      let N : ℝ := (N_A + N_B : ℕ)
      Ω = ω + (ε / N) *
        (N_A * (H₁ 0 + Ψ_A * (H₂ 0 + H₃ 0)) + N_B * (H₁ χ + Ψ_A * H₂ χ + Ψ_B * H₃ χ)) ∧
      0 = κ * Ψ_A + (ε / N) *
        (N_A * (H₄ 0 + Ψ_A * (H₅ 0 + H₆ 0)) + N_B * (H₄ χ + Ψ_A * H₅ χ + Ψ_B * H₆ χ)) ∧
      Ω = ω + (ε / N) *
        (N_A * (H₁ (-χ) + Ψ_B * H₂ (-χ) + Ψ_A * H₃ (-χ)) + N_B * (H₁ 0 + Ψ_B * (H₂ 0 + H₃ 0))) ∧
      0 = κ * Ψ_B + (ε / N) *
        (N_A * (H₄ (-χ) + Ψ_B * H₅ (-χ) + Ψ_A * H₆ (-χ)) +
          N_B * (H₄ 0 + Ψ_B * (H₅ 0 + H₆ 0))) := Iff.rfl

/-- Two-cluster phase profile ($0$ on $\mathrm{Fin}\,N_A$, $\chi$ on $\mathrm{Fin}\,N_B$). -/
def twoClusterPhase (N_A N_B : ℕ) (χ : ℝ) : Fin N_A ⊕ Fin N_B → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ χ)

/-- Two-cluster isostable configuration ($\Psi_A$ on $\mathrm{Fin}\,N_A$, $\Psi_B$ on
$\mathrm{Fin}\,N_B$). -/
def twoClusterIso (N_A N_B : ℕ) (Ψ_A Ψ_B : ℝ) : Fin N_A ⊕ Fin N_B → ℝ :=
  Sum.elim (fun _ ↦ Ψ_A) (fun _ ↦ Ψ_B)

@[simp, grind =] theorem twoClusterPhase_inl (N_A N_B : ℕ) (χ : ℝ) (i : Fin N_A) :
    twoClusterPhase N_A N_B χ (Sum.inl i) = 0 := rfl
@[simp, grind =] theorem twoClusterPhase_inr (N_A N_B : ℕ) (χ : ℝ) (j : Fin N_B) :
    twoClusterPhase N_A N_B χ (Sum.inr j) = χ := rfl
@[simp, grind =] theorem twoClusterIso_inl (N_A N_B : ℕ) (Ψ_A Ψ_B : ℝ) (i : Fin N_A) :
    twoClusterIso N_A N_B Ψ_A Ψ_B (Sum.inl i) = Ψ_A := rfl
@[simp, grind =] theorem twoClusterIso_inr (N_A N_B : ℕ) (Ψ_A Ψ_B : ℝ) (j : Fin N_B) :
    twoClusterIso N_A N_B Ψ_A Ψ_B (Sum.inr j) = Ψ_B := rfl

/-- For nonempty clusters ($N_A \ge 1, N_B \ge 1$), `IsTwoClusterExistence` is equivalent to
`IsPhaseLockedState` on $\mathrm{Fin}\,(N_A + N_B)$ via `finSumFinEquiv`. -/
theorem isTwoClusterExistence_iff_isPhaseLockedState {N_A N_B : ℕ} (hA : 1 ≤ N_A) (hB : 1 ≤ N_B)
    (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ω χ Ψ_A Ψ_B : ℝ) :
    IsTwoClusterExistence N_A N_B ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ω χ Ψ_A Ψ_B ↔
      IsPhaseLockedState ω κ ε (globalCoupling (N_A + N_B)) H₁ H₂ H₃ H₄ H₅ H₆
        (twoClusterPhase N_A N_B χ ∘ finSumFinEquiv.symm)
        (twoClusterIso N_A N_B Ψ_A Ψ_B ∘ finSumFinEquiv.symm) Ω := by
  have : Nonempty (Fin N_A) := ⟨⟨0, by omega⟩⟩; have : Nonempty (Fin N_B) := ⟨⟨0, by omega⟩⟩
  let Φ0 := twoClusterPhase N_A N_B χ; let Ψ0 := twoClusterIso N_A N_B Ψ_A Ψ_B
  have hsum_re (F₁ F₂ F₃ : ℝ → ℝ) (x : Fin N_A ⊕ Fin N_B) :
      ∑ j : Fin (N_A + N_B), globalCoupling (N_A + N_B) (finSumFinEquiv x) j *
        (F₁ ((Φ0 ∘ finSumFinEquiv.symm) j - (Φ0 ∘ finSumFinEquiv.symm) (finSumFinEquiv x)) +
          (Ψ0 ∘ finSumFinEquiv.symm) (finSumFinEquiv x) *
            F₂ ((Φ0 ∘ finSumFinEquiv.symm) j - (Φ0 ∘ finSumFinEquiv.symm) (finSumFinEquiv x)) +
          (Ψ0 ∘ finSumFinEquiv.symm) j *
            F₃ ((Φ0 ∘ finSumFinEquiv.symm) j - (Φ0 ∘ finSumFinEquiv.symm) (finSumFinEquiv x))) =
      ∑ y : Fin N_A ⊕ Fin N_B, ((1 : ℝ) / ((N_A + N_B : ℕ) : ℝ)) *
        (F₁ (Φ0 y - Φ0 x) + Ψ0 x * F₂ (Φ0 y - Φ0 x) + Ψ0 y * F₃ (Φ0 y - Φ0 x)) :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j ↦ by simp [globalCoupling_apply]
  dsimp only [Φ0, Ψ0] at hsum_re
  rw [isTwoClusterExistence_def, isPhaseLockedState_def, finSumFinEquiv.symm.forall_congr_left,
    finSumFinEquiv.symm.forall_congr_left]
  simp only [Equiv.symm_symm, averagedPhaseRHS_def, averagedIsoRHS_def, hsum_re]
  rw [Sum.forall, Sum.forall]
  simp only [Function.comp_apply, finSumFinEquiv.symm_apply_apply, Fintype.sum_sum_type,
    twoClusterPhase_inl, twoClusterPhase_inr, twoClusterIso_inl, twoClusterIso_inr, sub_zero,
    zero_sub, sub_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    forall_const]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨by linear_combination -h1, by linear_combination -h3⟩,
      ⟨by linear_combination -h2, by linear_combination -h4⟩⟩,
    fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨by linear_combination -h1, by linear_combination -h2,
      by linear_combination -h3, by linear_combination -h4⟩⟩

/-- Universal synchronous solution $(\Omega, 0, \Psi, \Psi)$ of the two-cluster equations. -/
theorem isTwoClusterExistence_sync {N_A N_B : ℕ} (hN : 1 ≤ N_A + N_B) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (hdenom : κ + ε * (H₅ 0 + H₆ 0) ≠ 0) :
    let Ψ : ℝ := -(ε * H₄ 0) / (κ + ε * (H₅ 0 + H₆ 0))
    let Ω : ℝ := ω + ε * (H₁ 0 + Ψ * (H₂ 0 + H₃ 0))
    IsTwoClusterExistence N_A N_B ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ω 0 Ψ Ψ := by
  have hN0 : (N_A : ℝ) + (N_B : ℝ) ≠ 0 := by
    simpa [Nat.cast_add] using (Nat.cast_ne_zero.mpr (by omega : N_A + N_B ≠ 0) :
      ((N_A + N_B : ℕ) : ℝ) ≠ 0)
  intro Ψ Ω; rw [isTwoClusterExistence_def]; simp only [neg_zero, Nat.cast_add]
  exact ⟨by dsimp only [Ω]; field_simp [hN0]; ring,
    by dsimp only [Ψ]; field_simp [hN0, hdenom]; ring,
    by dsimp only [Ω]; field_simp [hN0]; ring, by dsimp only [Ψ]; field_simp [hN0, hdenom]; ring⟩

/-- Linear $2 \times 2$ coefficient matrix governing $(\Psi_A, \Psi_B)$ at phase lag $\chi$. -/
noncomputable def twoClusterIsoMatrix (N_A N_B : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (χ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let N : ℝ := (N_A + N_B : ℕ); Matrix.of fun i j ↦ match i, j with
    | 0, 0 => κ + (ε / N) * ((N_A : ℝ) * (H₅ 0 + H₆ 0) + (N_B : ℝ) * H₅ χ)
    | 0, 1 => (ε / N) * ((N_B : ℝ) * H₆ χ) | 1, 0 => (ε / N) * ((N_A : ℝ) * H₆ (-χ))
    | 1, 1 => κ + (ε / N) * ((N_A : ℝ) * H₅ (-χ) + (N_B : ℝ) * (H₅ 0 + H₆ 0))

/-- Right-hand side vector of the $2 \times 2$ linear system for $(\Psi_A, \Psi_B)$. -/
noncomputable def twoClusterIsoRHS (N_A N_B : ℕ) (ε : ℝ) (H₄ : ℝ → ℝ) (χ : ℝ) : Fin 2 → ℝ :=
  let N : ℝ := (N_A + N_B : ℕ); fun i ↦ match i with
    | 0 => -(ε / N) * ((N_A : ℝ) * H₄ 0 + (N_B : ℝ) * H₄ χ)
    | 1 => -(ε / N) * ((N_A : ℝ) * H₄ (-χ) + (N_B : ℝ) * H₄ 0)

/-- Closed-form cluster-$\mathcal{C}_A$ isostable coordinate $\Psi_A(\chi)$. -/
noncomputable def twoClusterPsiA (N_A N_B : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (χ : ℝ) : ℝ :=
  let M := twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ; let r := twoClusterIsoRHS N_A N_B ε H₄ χ
  (M 1 1 * r 0 - M 0 1 * r 1) / M.det

/-- Closed-form cluster-$\mathcal{C}_B$ isostable coordinate $\Psi_B(\chi)$. -/
noncomputable def twoClusterPsiB (N_A N_B : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (χ : ℝ) : ℝ :=
  let M := twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ; let r := twoClusterIsoRHS N_A N_B ε H₄ χ
  (M 0 0 * r 1 - M 1 0 * r 0) / M.det

/-- Scalar phase-difference residual for $\chi$ after eliminating $(\Psi_A, \Psi_B)$. -/
noncomputable def twoClusterChiResidual (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ : ℝ) : ℝ :=
  let N : ℝ := (N_A + N_B : ℕ); let Ψ_A := twoClusterPsiA N_A N_B κ ε H₄ H₅ H₆ χ
  let Ψ_B := twoClusterPsiB N_A N_B κ ε H₄ H₅ H₆ χ
  (ε / N) *
    (((N_A : ℝ) * (H₁ 0 + Ψ_A * (H₂ 0 + H₃ 0)) + (N_B : ℝ) * (H₁ χ + Ψ_A * H₂ χ + Ψ_B * H₃ χ)) -
      ((N_A : ℝ) * (H₁ (-χ) + Ψ_B * H₂ (-χ) + Ψ_A * H₃ (-χ)) +
        (N_B : ℝ) * (H₁ 0 + Ψ_B * (H₂ 0 + H₃ 0))))

@[simp, grind =] theorem twoClusterIsoMatrix_apply (N_A N_B : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ)
    (χ : ℝ) (i j : Fin 2) :
    twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ i j = let N : ℝ := (N_A + N_B : ℕ); match i, j with
      | 0, 0 => κ + (ε / N) * ((N_A : ℝ) * (H₅ 0 + H₆ 0) + (N_B : ℝ) * H₅ χ)
      | 0, 1 => (ε / N) * ((N_B : ℝ) * H₆ χ) | 1, 0 => (ε / N) * ((N_A : ℝ) * H₆ (-χ))
      | 1, 1 => κ + (ε / N) * ((N_A : ℝ) * H₅ (-χ) + (N_B : ℝ) * (H₅ 0 + H₆ 0)) := rfl
@[simp, grind =] theorem twoClusterIsoRHS_apply (N_A N_B : ℕ) (ε : ℝ) (H₄ : ℝ → ℝ) (χ : ℝ)
    (i : Fin 2) :
    twoClusterIsoRHS N_A N_B ε H₄ χ i = let N : ℝ := (N_A + N_B : ℕ); match i with
      | 0 => -(ε / N) * ((N_A : ℝ) * H₄ 0 + (N_B : ℝ) * H₄ χ)
      | 1 => -(ε / N) * ((N_A : ℝ) * H₄ (-χ) + (N_B : ℝ) * H₄ 0) := rfl
theorem twoClusterPsiA_def (N_A N_B : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (χ : ℝ) :
    twoClusterPsiA N_A N_B κ ε H₄ H₅ H₆ χ =
      (twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ 1 1 * twoClusterIsoRHS N_A N_B ε H₄ χ 0 -
        twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ 0 1 * twoClusterIsoRHS N_A N_B ε H₄ χ 1) /
        (twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ).det := rfl
theorem twoClusterPsiB_def (N_A N_B : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (χ : ℝ) :
    twoClusterPsiB N_A N_B κ ε H₄ H₅ H₆ χ =
      (twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ 0 0 * twoClusterIsoRHS N_A N_B ε H₄ χ 1 -
        twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ 1 0 * twoClusterIsoRHS N_A N_B ε H₄ χ 0) /
        (twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ).det := rfl
theorem twoClusterChiResidual_def (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ : ℝ) :
    twoClusterChiResidual N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ =
      (ε / ((N_A + N_B : ℕ) : ℝ)) *
        (((N_A : ℝ) * (H₁ 0 + twoClusterPsiA N_A N_B κ ε H₄ H₅ H₆ χ * (H₂ 0 + H₃ 0)) +
            (N_B : ℝ) * (H₁ χ + twoClusterPsiA N_A N_B κ ε H₄ H₅ H₆ χ * H₂ χ +
              twoClusterPsiB N_A N_B κ ε H₄ H₅ H₆ χ * H₃ χ)) -
          ((N_A : ℝ) * (H₁ (-χ) + twoClusterPsiB N_A N_B κ ε H₄ H₅ H₆ χ * H₂ (-χ) +
              twoClusterPsiA N_A N_B κ ε H₄ H₅ H₆ χ * H₃ (-χ)) +
            (N_B : ℝ) * (H₁ 0 + twoClusterPsiB N_A N_B κ ε H₄ H₅ H₆ χ * (H₂ 0 + H₃ 0)))) := rfl

/-- Equivalence between the two-cluster isostable equations and
`twoClusterIsoMatrix *ᵥ ![Ψ_A, Ψ_B] = twoClusterIsoRHS`. -/
theorem twoCluster_iso_eq_iff_mulVec (N_A N_B : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    (let N : ℝ := (N_A + N_B : ℕ);
      0 = κ * Ψ_A + (ε / N) *
        (N_A * (H₄ 0 + Ψ_A * (H₅ 0 + H₆ 0)) + N_B * (H₄ χ + Ψ_A * H₅ χ + Ψ_B * H₆ χ)) ∧
      0 = κ * Ψ_B + (ε / N) *
        (N_A * (H₄ (-χ) + Ψ_B * H₅ (-χ) + Ψ_A * H₆ (-χ)) +
          N_B * (H₄ 0 + Ψ_B * (H₅ 0 + H₆ 0)))) ↔
      twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ *ᵥ ![Ψ_A, Ψ_B] =
        twoClusterIsoRHS N_A N_B ε H₄ χ := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, twoClusterIsoMatrix_apply, twoClusterIsoRHS_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Unique closed-form isostable solution when `(twoClusterIsoMatrix ...).det ≠ 0`. -/
theorem twoCluster_iso_solve_iff (N_A N_B : ℕ) (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ)
    (hdet : (twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ).det ≠ 0) :
    (let N : ℝ := (N_A + N_B : ℕ);
      0 = κ * Ψ_A + (ε / N) *
        (N_A * (H₄ 0 + Ψ_A * (H₅ 0 + H₆ 0)) + N_B * (H₄ χ + Ψ_A * H₅ χ + Ψ_B * H₆ χ)) ∧
      0 = κ * Ψ_B + (ε / N) *
        (N_A * (H₄ (-χ) + Ψ_B * H₅ (-χ) + Ψ_A * H₆ (-χ)) +
          N_B * (H₄ 0 + Ψ_B * (H₅ 0 + H₆ 0)))) ↔
      Ψ_A = twoClusterPsiA N_A N_B κ ε H₄ H₅ H₆ χ ∧
        Ψ_B = twoClusterPsiB N_A N_B κ ε H₄ H₅ H₆ χ := by
  rw [twoCluster_iso_eq_iff_mulVec, funext_iff, Fin.forall_fin_two]
  let M := twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ; let r := twoClusterIsoRHS N_A N_B ε H₄ χ
  have hMdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change (M 0 0 * Ψ_A + M 0 1 * Ψ_B = r 0 ∧ M 1 0 * Ψ_A + M 1 1 * Ψ_B = r 1) ↔
    Ψ_A = (M 1 1 * r 0 - M 0 1 * r 1) / M.det ∧ Ψ_B = (M 0 0 * r 1 - M 1 0 * r 0) / M.det
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ?_⟩
  · exact ⟨eq_div_of_mul_eq hdet (by rw [hMdet]; linear_combination M 1 1 * h0 - M 0 1 * h1),
      eq_div_of_mul_eq hdet (by rw [hMdet]; linear_combination M 0 0 * h1 - M 1 0 * h0)⟩
  · have hd0 : Ψ_A * M.det = M 1 1 * r 0 - M 0 1 * r 1 := by rw [hA]; exact div_mul_cancel₀ _ hdet
    have hd1 : Ψ_B * M.det = M 0 0 * r 1 - M 1 0 * r 0 := by rw [hB]; exact div_mul_cancel₀ _ hdet
    exact ⟨mul_right_cancel₀ hdet (by linear_combination M 0 0 * hd0 + M 0 1 * hd1 - r 0 * hMdet),
      mul_right_cancel₀ hdet (by linear_combination M 1 0 * hd0 + M 1 1 * hd1 - r 1 * hMdet)⟩

/-- Periodicity ($2\pi$) of `twoClusterChiResidual` for $2\pi$-periodic $H_1, \ldots, H_6$. -/
theorem periodic_twoClusterChiResidual (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (h1 : Function.Periodic H₁ (2 * Real.pi)) (h2 : Function.Periodic H₂ (2 * Real.pi))
    (h3 : Function.Periodic H₃ (2 * Real.pi)) (h4 : Function.Periodic H₄ (2 * Real.pi))
    (h5 : Function.Periodic H₅ (2 * Real.pi)) (h6 : Function.Periodic H₆ (2 * Real.pi)) :
    Function.Periodic (twoClusterChiResidual N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆) (2 * Real.pi) := by
  intro χ
  have hneg {H : ℝ → ℝ} (hH : Function.Periodic H (2 * Real.pi)) :
      H (-(χ + 2 * Real.pi)) = H (-χ) := by
    rw [show -(χ + 2 * Real.pi) = -χ - 2 * Real.pi by ring]; exact hH.sub_eq (-χ)
  have hM : twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ (χ + 2 * Real.pi) =
      twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [twoClusterIsoMatrix_apply, h5 χ, h6 χ, hneg h5, hneg h6]
  have hr : twoClusterIsoRHS N_A N_B ε H₄ (χ + 2 * Real.pi) =
      twoClusterIsoRHS N_A N_B ε H₄ χ := by
    ext i; fin_cases i <;> simp only [twoClusterIsoRHS_apply, h4 χ, hneg h4]
  simp only [twoClusterChiResidual_def, twoClusterPsiA_def, twoClusterPsiB_def, hM, hr,
    h1 χ, h2 χ, h3 χ, hneg h1, hneg h2, hneg h3]

/-- Exact 1D scalar root reduction for two-cluster existence when
`(twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ).det ≠ 0`. -/
theorem twoClusterChiResidual_eq_zero_iff (N_A N_B : ℕ) (ω κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ : ℝ)
    (hdet : (twoClusterIsoMatrix N_A N_B κ ε H₅ H₆ χ).det ≠ 0) :
    twoClusterChiResidual N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ = 0 ↔
      ∃ Ω Ψ_A Ψ_B : ℝ, IsTwoClusterExistence N_A N_B ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ Ω χ Ψ_A Ψ_B := by
  let N : ℝ := (N_A + N_B : ℕ); let ΨA := twoClusterPsiA N_A N_B κ ε H₄ H₅ H₆ χ
  let ΨB := twoClusterPsiB N_A N_B κ ε H₄ H₅ H₆ χ
  refine ⟨fun hres ↦ ?_, fun ⟨Ω, Ψ_A, Ψ_B, hex⟩ ↦ ?_⟩
  · have ⟨hA, hB⟩ := (twoCluster_iso_solve_iff N_A N_B κ ε H₄ H₅ H₆ χ ΨA ΨB hdet).mpr ⟨rfl, rfl⟩
    refine ⟨ω + (ε / N) * ((N_A : ℝ) * (H₁ 0 + ΨA * (H₂ 0 + H₃ 0)) +
      (N_B : ℝ) * (H₁ χ + ΨA * H₂ χ + ΨB * H₃ χ)), ΨA, ΨB, ?_⟩
    rw [isTwoClusterExistence_def]; rw [twoClusterChiResidual_def] at hres
    exact ⟨rfl, hA, by linarith, hB⟩
  · rw [isTwoClusterExistence_def] at hex; rcases hex with ⟨hthA, hA, hthB, hB⟩
    obtain ⟨rfl, rfl⟩ :=
      (twoCluster_iso_solve_iff N_A N_B κ ε H₄ H₅ H₆ χ Ψ_A Ψ_B hdet).mp ⟨hA, hB⟩
    rw [twoClusterChiResidual_def]; linarith

end TwoClusterExistence

section TwoClusterJacobian

/-- Cluster-$\mathcal{C}_A$ self-interaction $2 \times 2$ matrix $\mathcal{A}$. -/
noncomputable def twoClusterA (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ_A : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦ (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
    | 0, 0 => deriv H₁ 0 + Ψ_A * (deriv H₂ 0 + deriv H₃ 0) | 0, 1 => H₃ 0
    | 1, 0 => deriv H₄ 0 + Ψ_A * (deriv H₅ 0 + deriv H₆ 0) | 1, 1 => H₆ 0

/-- Cross-cluster $\mathcal{C}_A \leftarrow \mathcal{C}_B$ interaction matrix $\mathcal{B}$. -/
noncomputable def twoClusterB (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦ (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
    | 0, 0 => deriv H₁ χ + Ψ_A * deriv H₂ χ + Ψ_B * deriv H₃ χ | 0, 1 => H₃ χ
    | 1, 0 => deriv H₄ χ + Ψ_A * deriv H₅ χ + Ψ_B * deriv H₆ χ | 1, 1 => H₆ χ

/-- Cross-cluster $\mathcal{C}_B \leftarrow \mathcal{C}_A$ interaction matrix $\mathcal{C}$. -/
noncomputable def twoClusterC (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦ (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
    | 0, 0 => deriv H₁ (-χ) + Ψ_B * deriv H₂ (-χ) + Ψ_A * deriv H₃ (-χ) | 0, 1 => H₃ (-χ)
    | 1, 0 => deriv H₄ (-χ) + Ψ_B * deriv H₅ (-χ) + Ψ_A * deriv H₆ (-χ) | 1, 1 => H₆ (-χ)

/-- Cluster-$\mathcal{C}_B$ self-interaction $2 \times 2$ matrix $\mathcal{D}$. -/
noncomputable def twoClusterD (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Ψ_B : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦ (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
    | 0, 0 => deriv H₁ 0 + Ψ_B * (deriv H₂ 0 + deriv H₃ 0) | 0, 1 => H₃ 0
    | 1, 0 => deriv H₄ 0 + Ψ_B * (deriv H₅ 0 + deriv H₆ 0) | 1, 1 => H₆ 0

/-- Intracluster $2 \times 2$ stability matrix $\mathcal{S}^A$ for cluster $\mathcal{C}_A$. -/
noncomputable def twoClusterSA (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A := twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A
  let B := twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B; let N : ℝ := (N_A + N_B : ℕ)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(N_A : ℝ) * A 0 0 - (N_B : ℝ) * B 0 0
    | 0, 1 => ε * ((N_A : ℝ) * H₂ 0 + (N_B : ℝ) * H₂ χ) / N
    | 1, 0 => -(N_A : ℝ) * A 1 0 - (N_B : ℝ) * B 1 0
    | 1, 1 => κ + ε * ((N_A : ℝ) * H₅ 0 + (N_B : ℝ) * H₅ χ) / N

/-- Intracluster $2 \times 2$ stability matrix $\mathcal{S}^B$ for cluster $\mathcal{C}_B$. -/
noncomputable def twoClusterSB (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let C := twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
  let D := twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B; let N : ℝ := (N_A + N_B : ℕ)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(N_A : ℝ) * C 0 0 - (N_B : ℝ) * D 0 0
    | 0, 1 => ε * ((N_A : ℝ) * H₂ (-χ) + (N_B : ℝ) * H₂ 0) / N
    | 1, 0 => -(N_A : ℝ) * C 1 0 - (N_B : ℝ) * D 1 0
    | 1, 1 => κ + ε * ((N_A : ℝ) * H₅ (-χ) + (N_B : ℝ) * H₅ 0) / N

/-- Intercluster $4 \times 4$ block stability matrix $\mathcal{J}_M$. -/
noncomputable def twoClusterJM (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B +
      (N_A : ℝ) • twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A)
    ((N_B : ℝ) • twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)
    ((N_A : ℝ) • twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)
    (twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B +
      (N_B : ℝ) • twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B)

@[simp, grind =] theorem twoClusterA_apply (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ_A : ℝ) (i j : Fin 2) :
    twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A i j =
      (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
        | 0, 0 => deriv H₁ 0 + Ψ_A * (deriv H₂ 0 + deriv H₃ 0) | 0, 1 => H₃ 0
        | 1, 0 => deriv H₄ 0 + Ψ_A * (deriv H₅ 0 + deriv H₆ 0) | 1, 1 => H₆ 0 := rfl
@[simp, grind =] theorem twoClusterB_apply (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) (i j : Fin 2) :
    twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B i j =
      (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
        | 0, 0 => deriv H₁ χ + Ψ_A * deriv H₂ χ + Ψ_B * deriv H₃ χ | 0, 1 => H₃ χ
        | 1, 0 => deriv H₄ χ + Ψ_A * deriv H₅ χ + Ψ_B * deriv H₆ χ | 1, 1 => H₆ χ := rfl
@[simp, grind =] theorem twoClusterC_apply (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) (i j : Fin 2) :
    twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B i j =
      (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
        | 0, 0 => deriv H₁ (-χ) + Ψ_B * deriv H₂ (-χ) + Ψ_A * deriv H₃ (-χ) | 0, 1 => H₃ (-χ)
        | 1, 0 => deriv H₄ (-χ) + Ψ_B * deriv H₅ (-χ) + Ψ_A * deriv H₆ (-χ) | 1, 1 => H₆ (-χ) :=
  rfl
@[simp, grind =] theorem twoClusterD_apply (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (Ψ_B : ℝ) (i j : Fin 2) :
    twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B i j =
      (ε / ((N_A + N_B : ℕ) : ℝ)) * match i, j with
        | 0, 0 => deriv H₁ 0 + Ψ_B * (deriv H₂ 0 + deriv H₃ 0) | 0, 1 => H₃ 0
        | 1, 0 => deriv H₄ 0 + Ψ_B * (deriv H₅ 0 + deriv H₆ 0) | 1, 1 => H₆ 0 := rfl
@[simp, grind =] theorem twoClusterSA_apply (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) (i j : Fin 2) :
    twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B i j = match i, j with
      | 0, 0 => -(N_A : ℝ) * twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A 0 0 -
          (N_B : ℝ) * twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 0
      | 0, 1 => ε * ((N_A : ℝ) * H₂ 0 + (N_B : ℝ) * H₂ χ) / ((N_A + N_B : ℕ) : ℝ)
      | 1, 0 => -(N_A : ℝ) * twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A 1 0 -
          (N_B : ℝ) * twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 0
      | 1, 1 => κ + ε * ((N_A : ℝ) * H₅ 0 + (N_B : ℝ) * H₅ χ) / ((N_A + N_B : ℕ) : ℝ) := rfl
@[simp, grind =] theorem twoClusterSB_apply (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) (i j : Fin 2) :
    twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B i j = match i, j with
      | 0, 0 => -(N_A : ℝ) * twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 0 -
          (N_B : ℝ) * twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B 0 0
      | 0, 1 => ε * ((N_A : ℝ) * H₂ (-χ) + (N_B : ℝ) * H₂ 0) / ((N_A + N_B : ℕ) : ℝ)
      | 1, 0 => -(N_A : ℝ) * twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 0 -
          (N_B : ℝ) * twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B 1 0
      | 1, 1 => κ + ε * ((N_A : ℝ) * H₅ (-χ) + (N_B : ℝ) * H₅ 0) / ((N_A + N_B : ℕ) : ℝ) := rfl
theorem twoClusterJM_def (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B = Matrix.fromBlocks
      (twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B +
        (N_A : ℝ) • twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A)
      ((N_B : ℝ) • twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)
      ((N_A : ℝ) • twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)
      (twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B +
        (N_B : ℝ) • twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B) := rfl

/-- Upper-left $(N_A + N_B) \times (N_A + N_B)$ Jacobian block $\mathcal{H}^{(1)}$. -/
noncomputable def twoClusterJacBlock1 (N_A N_B : ℕ) (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    Matrix (Fin N_A ⊕ Fin N_B) (Fin N_A ⊕ Fin N_B) ℝ :=
  let Φ := twoClusterPhase N_A N_B χ; let Ψ := twoClusterIso N_A N_B Ψ_A Ψ_B
  let w : ℝ := (1 : ℝ) / ((N_A + N_B : ℕ) : ℝ)
  Matrix.of fun i j ↦
    ε * w * (deriv H₁ (Φ j - Φ i) + Ψ i * deriv H₂ (Φ j - Φ i) + Ψ j * deriv H₃ (Φ j - Φ i)) -
      if i = j then ε * ∑ k : Fin N_A ⊕ Fin N_B, w *
        (deriv H₁ (Φ k - Φ i) + Ψ i * deriv H₂ (Φ k - Φ i) + Ψ k * deriv H₃ (Φ k - Φ i)) else 0

/-- Upper-right $(N_A + N_B) \times (N_A + N_B)$ Jacobian block $\mathcal{H}^{(2)}$. -/
noncomputable def twoClusterJacBlock2 (N_A N_B : ℕ) (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (χ : ℝ) :
    Matrix (Fin N_A ⊕ Fin N_B) (Fin N_A ⊕ Fin N_B) ℝ :=
  let Φ := twoClusterPhase N_A N_B χ; let w : ℝ := (1 : ℝ) / ((N_A + N_B : ℕ) : ℝ)
  Matrix.of fun i j ↦ ε * w * H₃ (Φ j - Φ i) +
    if i = j then ε * ∑ k : Fin N_A ⊕ Fin N_B, w * H₂ (Φ k - Φ i) else 0

/-- Lower-left $(N_A + N_B) \times (N_A + N_B)$ Jacobian block $\mathcal{H}^{(3)}$. -/
noncomputable def twoClusterJacBlock3 (N_A N_B : ℕ) (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    Matrix (Fin N_A ⊕ Fin N_B) (Fin N_A ⊕ Fin N_B) ℝ :=
  let Φ := twoClusterPhase N_A N_B χ; let Ψ := twoClusterIso N_A N_B Ψ_A Ψ_B
  let w : ℝ := (1 : ℝ) / ((N_A + N_B : ℕ) : ℝ)
  Matrix.of fun i j ↦
    ε * w * (deriv H₄ (Φ j - Φ i) + Ψ i * deriv H₅ (Φ j - Φ i) + Ψ j * deriv H₆ (Φ j - Φ i)) -
      if i = j then ε * ∑ k : Fin N_A ⊕ Fin N_B, w *
        (deriv H₄ (Φ k - Φ i) + Ψ i * deriv H₅ (Φ k - Φ i) + Ψ k * deriv H₆ (Φ k - Φ i)) else 0

/-- Lower-right $(N_A + N_B) \times (N_A + N_B)$ Jacobian block $\mathcal{H}^{(4)}$. -/
noncomputable def twoClusterJacBlock4 (N_A N_B : ℕ) (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (χ : ℝ) :
    Matrix (Fin N_A ⊕ Fin N_B) (Fin N_A ⊕ Fin N_B) ℝ :=
  let Φ := twoClusterPhase N_A N_B χ; let w : ℝ := (1 : ℝ) / ((N_A + N_B : ℕ) : ℝ)
  Matrix.of fun i j ↦ ε * w * H₆ (Φ j - Φ i) +
    if i = j then κ + ε * ∑ k : Fin N_A ⊕ Fin N_B, w * H₅ (Φ k - Φ i) else 0

/-- Full $2(N_A + N_B) \times 2(N_A + N_B)$ two-cluster Jacobian $\mathcal{J}$. -/
noncomputable def twoClusterJacobian (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    Matrix ((Fin N_A ⊕ Fin N_B) ⊕ (Fin N_A ⊕ Fin N_B))
      ((Fin N_A ⊕ Fin N_B) ⊕ (Fin N_A ⊕ Fin N_B)) ℝ :=
  Matrix.fromBlocks
    (twoClusterJacBlock1 N_A N_B ε H₁ H₂ H₃ χ Ψ_A Ψ_B) (twoClusterJacBlock2 N_A N_B ε H₂ H₃ χ)
    (twoClusterJacBlock3 N_A N_B ε H₄ H₅ H₆ χ Ψ_A Ψ_B) (twoClusterJacBlock4 N_A N_B κ ε H₅ H₆ χ)

theorem twoClusterJacobian_def (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    twoClusterJacobian N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B = Matrix.fromBlocks
      (twoClusterJacBlock1 N_A N_B ε H₁ H₂ H₃ χ Ψ_A Ψ_B) (twoClusterJacBlock2 N_A N_B ε H₂ H₃ χ)
      (twoClusterJacBlock3 N_A N_B ε H₄ H₅ H₆ χ Ψ_A Ψ_B)
      (twoClusterJacBlock4 N_A N_B κ ε H₅ H₆ χ) := rfl

/-- Reindexing `plJacobian` on $\mathrm{Fin}\,(N_A + N_B)$ along
`Equiv.sumCongr finSumFinEquiv finSumFinEquiv` yields `twoClusterJacobian`. -/
theorem plJacobian_reindex_eq_twoClusterJacobian (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    Matrix.reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).symm
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).symm
        (plJacobian κ ε (globalCoupling (N_A + N_B)) H₁ H₂ H₃ H₄ H₅ H₆
          (twoClusterPhase N_A N_B χ ∘ finSumFinEquiv.symm)
          (twoClusterIso N_A N_B Ψ_A Ψ_B ∘ finSumFinEquiv.symm)) =
      twoClusterJacobian N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B := by
  let Φ0 := twoClusterPhase N_A N_B χ; let Ψ0 := twoClusterIso N_A N_B Ψ_A Ψ_B
  let Φ := Φ0 ∘ finSumFinEquiv.symm; let Ψ := Ψ0 ∘ finSumFinEquiv.symm
  let w : ℝ := (1 : ℝ) / ((N_A + N_B : ℕ) : ℝ)
  have hsum_deriv (F₁ F₂ F₃ : ℝ → ℝ) (i : Fin N_A ⊕ Fin N_B) :
      ∑ k : Fin (N_A + N_B), globalCoupling (N_A + N_B) (finSumFinEquiv i) k *
        xiTheta F₁ F₂ F₃ Φ Ψ (finSumFinEquiv i) k = ∑ k : Fin N_A ⊕ Fin N_B,
        w * (deriv F₁ (Φ0 k - Φ0 i) + Ψ0 i * deriv F₂ (Φ0 k - Φ0 i) +
          Ψ0 k * deriv F₃ (Φ0 k - Φ0 i)) :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun k ↦ by
      simp only [Φ, Ψ, w, globalCoupling_apply, xiTheta_apply, Function.comp_apply,
        finSumFinEquiv.symm_apply_apply]
  have hsum_val (F : ℝ → ℝ) (i : Fin N_A ⊕ Fin N_B) :
      ∑ k : Fin (N_A + N_B), globalCoupling (N_A + N_B) (finSumFinEquiv i) k *
        F (Φ k - Φ (finSumFinEquiv i)) = ∑ k : Fin N_A ⊕ Fin N_B, w * F (Φ0 k - Φ0 i) :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun k ↦ by
      simp only [Φ, w, globalCoupling_apply, Function.comp_apply, finSumFinEquiv.symm_apply_apply]
  ext (i | i) (j | j)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, plJacobian_def, Matrix.fromBlocks_apply₁₁,
      jacBlock1_apply, finSumFinEquiv.apply_eq_iff_eq, twoClusterJacobian_def,
      twoClusterJacBlock1, Matrix.of_apply]
    change _ - (if i = j then ε * ∑ k, globalCoupling (N_A + N_B) _ k *
      xiTheta H₁ H₂ H₃ Φ Ψ _ k else 0) = _; rw [hsum_deriv H₁ H₂ H₃ i]
    simp only [globalCoupling_apply, xiTheta_apply, Φ0, Ψ0, w, Function.comp_apply,
      finSumFinEquiv.symm_apply_apply]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, plJacobian_def, Matrix.fromBlocks_apply₁₂,
      jacBlock2_apply, finSumFinEquiv.apply_eq_iff_eq, twoClusterJacobian_def,
      twoClusterJacBlock2, Matrix.of_apply]
    change _ + (if i = j then ε * ∑ k, globalCoupling (N_A + N_B) _ k *
      H₂ (Φ k - Φ (finSumFinEquiv i)) else 0) = _; rw [hsum_val H₂ i]
    simp only [globalCoupling_apply, Φ0, w, Function.comp_apply, finSumFinEquiv.symm_apply_apply]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, plJacobian_def, Matrix.fromBlocks_apply₂₁,
      jacBlock3_apply, finSumFinEquiv.apply_eq_iff_eq, twoClusterJacobian_def,
      twoClusterJacBlock3, Matrix.of_apply]
    have hxi : xiPsi H₄ H₅ H₆ Φ Ψ = xiTheta H₄ H₅ H₆ Φ Ψ := rfl
    change _ - (if i = j then ε * ∑ k, globalCoupling (N_A + N_B) _ k *
      xiPsi H₄ H₅ H₆ Φ Ψ _ k else 0) = _; rw [hxi, hsum_deriv H₄ H₅ H₆ i]
    simp only [globalCoupling_apply, xiTheta_apply, Φ, Ψ, Φ0, Ψ0, w, Function.comp_apply,
      finSumFinEquiv.symm_apply_apply]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inr, plJacobian_def, Matrix.fromBlocks_apply₂₂,
      jacBlock4_apply, finSumFinEquiv.apply_eq_iff_eq, twoClusterJacobian_def,
      twoClusterJacBlock4, Matrix.of_apply]
    change _ + (if i = j then κ + ε * ∑ k, globalCoupling (N_A + N_B) _ k *
      H₅ (Φ k - Φ (finSumFinEquiv i)) else 0) = _; rw [hsum_val H₅ i]
    simp only [globalCoupling_apply, Φ0, w, Function.comp_apply, finSumFinEquiv.symm_apply_apply]

private lemma twoClusterBlock_deriv_eq (N_A N_B : ℕ) (ε : ℝ) (F₁ F₂ F₃ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    let Φ := twoClusterPhase N_A N_B χ; let Ψ := twoClusterIso N_A N_B Ψ_A Ψ_B
    let N : ℝ := (N_A + N_B : ℕ); let w : ℝ := (1 : ℝ) / N
    let a := (ε / N) * (deriv F₁ 0 + Ψ_A * (deriv F₂ 0 + deriv F₃ 0))
    let b := (ε / N) * (deriv F₁ χ + Ψ_A * deriv F₂ χ + Ψ_B * deriv F₃ χ)
    let c := (ε / N) * (deriv F₁ (-χ) + Ψ_B * deriv F₂ (-χ) + Ψ_A * deriv F₃ (-χ))
    let d := (ε / N) * (deriv F₁ 0 + Ψ_B * (deriv F₂ 0 + deriv F₃ 0))
    (Matrix.of fun i j : Fin N_A ⊕ Fin N_B ↦
      ε * w * (deriv F₁ (Φ j - Φ i) + Ψ i * deriv F₂ (Φ j - Φ i) + Ψ j * deriv F₃ (Φ j - Φ i)) -
        if i = j then ε * ∑ k : Fin N_A ⊕ Fin N_B, w *
          (deriv F₁ (Φ k - Φ i) + Ψ i * deriv F₂ (Φ k - Φ i) + Ψ k * deriv F₃ (Φ k - Φ i))
        else 0) =
      Matrix.fromBlocks
        (a • Matrix.of (fun _ _ : Fin N_A ↦ (1 : ℝ)) + (-(N_A : ℝ) * a - (N_B : ℝ) * b) • 1)
        (b • Matrix.of (fun _ _ ↦ (1 : ℝ))) (c • Matrix.of (fun _ _ ↦ (1 : ℝ)))
        (d • Matrix.of (fun _ _ : Fin N_B ↦ (1 : ℝ)) + (-(N_A : ℝ) * c - (N_B : ℝ) * d) • 1) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j <;> simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr,
      twoClusterIso_inl, twoClusterIso_inr, sub_self, sub_zero, Sum.inl.injEq, hij, ↓reduceIte,
      Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] <;> ring
  · simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr, twoClusterIso_inl,
      twoClusterIso_inr, sub_zero, reduceCtorEq, ↓reduceIte, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr, twoClusterIso_inl,
      twoClusterIso_inr, zero_sub, sub_zero, reduceCtorEq, ↓reduceIte, Matrix.fromBlocks_apply₂₁,
      Matrix.smul_apply, smul_eq_mul]; ring
  · by_cases hij : i = j <;> simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr,
      twoClusterIso_inl, twoClusterIso_inr, sub_self, sub_zero, zero_sub, Sum.inr.injEq, hij,
      ↓reduceIte, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] <;> ring

private lemma twoClusterBlock_val_eq (N_A N_B : ℕ) (c₀ ε : ℝ) (F₂ F₃ : ℝ → ℝ) (χ : ℝ) :
    let Φ := twoClusterPhase N_A N_B χ; let N : ℝ := (N_A + N_B : ℕ); let w : ℝ := (1 : ℝ) / N
    (Matrix.of fun i j : Fin N_A ⊕ Fin N_B ↦ ε * w * F₃ (Φ j - Φ i) +
      if i = j then c₀ + ε * ∑ k : Fin N_A ⊕ Fin N_B, w * F₂ (Φ k - Φ i) else 0) =
      Matrix.fromBlocks
        (((ε / N) * F₃ 0) • Matrix.of (fun _ _ : Fin N_A ↦ (1 : ℝ)) +
          (c₀ + ε * ((N_A : ℝ) * F₂ 0 + (N_B : ℝ) * F₂ χ) / N) • 1)
        (((ε / N) * F₃ χ) • Matrix.of (fun _ _ ↦ (1 : ℝ)))
        (((ε / N) * F₃ (-χ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)))
        (((ε / N) * F₃ 0) • Matrix.of (fun _ _ : Fin N_B ↦ (1 : ℝ)) +
          (c₀ + ε * ((N_A : ℝ) * F₂ (-χ) + (N_B : ℝ) * F₂ 0) / N) • 1) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j <;> simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr,
      sub_self, sub_zero, Sum.inl.injEq, hij, ↓reduceIte, Fintype.sum_sum_type, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;> ring
  · simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr, sub_zero, add_zero,
      reduceCtorEq, ↓reduceIte, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr, zero_sub, add_zero,
      reduceCtorEq, ↓reduceIte, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]; ring
  · by_cases hij : i = j <;> simp only [Matrix.of_apply, twoClusterPhase_inl, twoClusterPhase_inr,
      sub_self, zero_sub, Sum.inr.injEq, hij, ↓reduceIte, Fintype.sum_sum_type, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;> ring

/-- Cluster-block decomposition of $\mathcal{H}^{(1)}$ at a two-cluster state. -/
theorem twoClusterJacBlock1_eq (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) :
    twoClusterJacBlock1 N_A N_B ε H₁ H₂ H₃ χ Ψ_A Ψ_B = Matrix.fromBlocks
      (twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A 0 0 • Matrix.of (fun _ _ : Fin N_A ↦ (1 : ℝ)) +
        twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 0 • 1)
      (twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 0 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 0 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B 0 0 • Matrix.of (fun _ _ : Fin N_B ↦ (1 : ℝ)) +
        twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 0 • 1) :=
  twoClusterBlock_deriv_eq N_A N_B ε H₁ H₂ H₃ χ Ψ_A Ψ_B

/-- Cluster-block decomposition of $\mathcal{H}^{(2)}$ at a two-cluster state. -/
theorem twoClusterJacBlock2_eq (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) :
    twoClusterJacBlock2 N_A N_B ε H₂ H₃ χ = Matrix.fromBlocks
      (twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A 0 1 • Matrix.of (fun _ _ : Fin N_A ↦ (1 : ℝ)) +
        twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 1 • 1)
      (twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 1 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 1 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B 0 1 • Matrix.of (fun _ _ : Fin N_B ↦ (1 : ℝ)) +
        twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 0 1 • 1) := by
  have h := twoClusterBlock_val_eq N_A N_B 0 ε H₂ H₃ χ; ext i j
  simpa only [twoClusterJacBlock2, twoClusterA_apply, twoClusterB_apply, twoClusterC_apply,
    twoClusterD_apply, twoClusterSA_apply, twoClusterSB_apply, zero_add] using
    congrFun (congrFun h i) j

/-- Cluster-block decomposition of $\mathcal{H}^{(3)}$ at a two-cluster state. -/
theorem twoClusterJacBlock3_eq (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) :
    twoClusterJacBlock3 N_A N_B ε H₄ H₅ H₆ χ Ψ_A Ψ_B = Matrix.fromBlocks
      (twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A 1 0 • Matrix.of (fun _ _ : Fin N_A ↦ (1 : ℝ)) +
        twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 0 • 1)
      (twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 0 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 0 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B 1 0 • Matrix.of (fun _ _ : Fin N_B ↦ (1 : ℝ)) +
        twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 0 • 1) :=
  twoClusterBlock_deriv_eq N_A N_B ε H₄ H₅ H₆ χ Ψ_A Ψ_B

/-- Cluster-block decomposition of $\mathcal{H}^{(4)}$ at a two-cluster state. -/
theorem twoClusterJacBlock4_eq (N_A N_B : ℕ) (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    (χ Ψ_A Ψ_B : ℝ) :
    twoClusterJacBlock4 N_A N_B κ ε H₅ H₆ χ = Matrix.fromBlocks
      (twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A 1 1 • Matrix.of (fun _ _ : Fin N_A ↦ (1 : ℝ)) +
        twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 1 • 1)
      (twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 1 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 1 • Matrix.of (fun _ _ ↦ (1 : ℝ)))
      (twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B 1 1 • Matrix.of (fun _ _ : Fin N_B ↦ (1 : ℝ)) +
        twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B 1 1 • 1) :=
  twoClusterBlock_val_eq N_A N_B κ ε H₅ H₆ χ

/-- Generalized matrix determinant lemma:
$\det(P + U Q V^T) = \det(Q^{-1} + V^T P^{-1} U) \det(Q) \det(P)$. -/
theorem det_add_mul_mul_of_isUnit {n m R : Type*} [CommRing R] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {P : Matrix n n R} {Q : Matrix m m R}
    (U V : Matrix n m R) (hP : IsUnit P) (hQ : IsUnit Q) :
    (P + U * Q * Vᵀ).det = (Q⁻¹ + Vᵀ * P⁻¹ * U).det * Q.det * P.det := by
  rw [Matrix.det_add_mul_mul_eq_mul_det U Vᵀ hP hQ]; ring

private lemma clusterElim_mul_inv {R : Type*} [CommRing R] (n : ℕ) :
    (1 - Matrix.of fun i j : Fin (n + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0) *
    (1 + Matrix.of fun i j : Fin (n + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0) = 1 := by
  let E := Matrix.of fun i j : Fin (n + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0
  have hE_sq : E * E = 0 := by
    ext i j; simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = 0 <;> simp [hk]
  change (1 - E) * (1 + E) = 1; rw [sub_mul, one_mul, mul_add, mul_one, hE_sq]; abel

private lemma clusterElim_ones_mul_inv {R : Type*} [CommRing R] (n m : ℕ) :
    (1 - Matrix.of fun i j : Fin (n + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0) *
    Matrix.of (fun _ : Fin (n + 1) ↦ fun _ : Fin (m + 1) ↦ (1 : R)) *
    (1 + Matrix.of fun i j : Fin (m + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0) =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then ((m + 1 : ℕ) : R) else 1) else 0 := by
  let En := Matrix.of fun i j : Fin (n + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0
  let Em := Matrix.of fun i j : Fin (m + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0
  have hleft : (1 - En) * Matrix.of (fun _ : Fin (n + 1) ↦ fun _ : Fin (m + 1) ↦ (1 : R)) =
      Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by
    ext i r; rw [Matrix.sub_mul, Matrix.one_mul]
    by_cases hi : i = 0 <;> simp [En, Matrix.mul_apply, hi]
  change (1 - En) * _ * (1 + Em) = _; rw [hleft, Matrix.mul_add, Matrix.mul_one]; ext i j
  by_cases hi : i = 0
  · subst hi; by_cases hj : j = 0
    · subst hj; simp [Matrix.mul_apply, Em, Fin.sum_univ_succ, Fin.succ_ne_zero]; ring
    · simp [Em, Matrix.mul_apply, hj]
  · simp [Em, Matrix.mul_apply, hi]

private lemma det_twoCluster_abstract {N_A N_B : ℕ} (hA : 1 ≤ N_A) (hB : 1 ≤ N_B)
    {R : Type*} [CommRing R] (A B C D SA SB : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.fromBlocks
      (A ⊗ₖ Matrix.of (fun _ _ : Fin N_A ↦ (1 : R)) + SA ⊗ₖ (1 : Matrix (Fin N_A) (Fin N_A) R))
      (B ⊗ₖ Matrix.of (fun _ : Fin N_A ↦ fun _ : Fin N_B ↦ (1 : R)))
      (C ⊗ₖ Matrix.of (fun _ : Fin N_B ↦ fun _ : Fin N_A ↦ (1 : R)))
      (D ⊗ₖ Matrix.of (fun _ _ : Fin N_B ↦ (1 : R)) +
        SB ⊗ₖ (1 : Matrix (Fin N_B) (Fin N_B) R))).det =
      SA.det ^ (N_A - 1) * SB.det ^ (N_B - 1) *
        (Matrix.fromBlocks (SA + (N_A : R) • A) ((N_B : R) • B)
          ((N_A : R) • C) (SB + (N_B : R) • D)).det := by
  cases N_A with | zero => omega | succ kA => ?_
  cases N_B with | zero => omega | succ kB => ?_
  let EA := Matrix.of fun i j : Fin (kA + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0
  let EB := Matrix.of fun i j : Fin (kB + 1) ↦ if i ≠ 0 ∧ j = 0 then (1 : R) else 0
  let C1 (n m : ℕ) : Matrix (Fin (n + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then ((m + 1 : ℕ) : R) else 1) else 0
  let P := Matrix.fromBlocks ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 - EA)) 0 0
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 - EB))
  let Pinv := Matrix.fromBlocks ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 + EA)) 0 0
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 + EB))
  have hP_mul : P * Pinv = 1 := by
    dsimp only [P, Pinv, EA, EB]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, clusterElim_mul_inv kA, clusterElim_mul_inv kB, Matrix.one_kronecker_one]
    ext (⟨a, i⟩ | ⟨b, j⟩) (⟨a', i'⟩ | ⟨b', j'⟩) <;> simp [Matrix.one_apply]
  let M := Matrix.fromBlocks
    (A ⊗ₖ Matrix.of (fun _ _ : Fin (kA + 1) ↦ (1 : R)) +
      SA ⊗ₖ (1 : Matrix (Fin (kA + 1)) (Fin (kA + 1)) R))
    (B ⊗ₖ Matrix.of (fun _ : Fin (kA + 1) ↦ fun _ : Fin (kB + 1) ↦ (1 : R)))
    (C ⊗ₖ Matrix.of (fun _ : Fin (kB + 1) ↦ fun _ : Fin (kA + 1) ↦ (1 : R)))
    (D ⊗ₖ Matrix.of (fun _ _ : Fin (kB + 1) ↦ (1 : R)) +
      SB ⊗ₖ (1 : Matrix (Fin (kB + 1)) (Fin (kB + 1)) R))
  have hdetM : M.det = (P * M * Pinv).det := by
    have hPdet : P.det * Pinv.det = 1 := by rw [← Matrix.det_mul, hP_mul, Matrix.det_one]
    calc M.det = (P.det * Pinv.det) * M.det := by rw [hPdet, one_mul]
      _ = (P * M * Pinv).det := by rw [Matrix.det_mul, Matrix.det_mul]; ring
  let e : (Fin 2 × Fin (kA + 1)) ⊕ (Fin 2 × Fin (kB + 1)) ≃
      (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 × (Fin kA ⊕ Fin kB)) :=
    { toFun := Sum.elim
        (fun ⟨a, i⟩ ↦ Fin.cases (Sum.inl (Sum.inl a)) (fun t ↦ Sum.inr (a, Sum.inl t)) i)
        (fun ⟨b, j⟩ ↦ Fin.cases (Sum.inl (Sum.inr b)) (fun t ↦ Sum.inr (b, Sum.inr t)) j)
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl a) => Sum.inl (a, 0) | Sum.inl (Sum.inr b) => Sum.inr (b, 0)
        | Sum.inr (a, Sum.inl i) => Sum.inl (a, i.succ)
        | Sum.inr (b, Sum.inr j) => Sum.inr (b, j.succ)
      left_inv := fun s ↦ by
        rcases s with ⟨_, i⟩ | ⟨_, j⟩ <;> [cases i using Fin.cases; cases j using Fin.cases] <;>
          rfl
      right_inv := fun s ↦ by rcases s with (a | b) | ⟨a, i | j⟩ <;> rfl }
  have hblk : P * M * Pinv = Matrix.fromBlocks
      (A ⊗ₖ C1 kA kA + SA ⊗ₖ (1 : Matrix (Fin (kA + 1)) (Fin (kA + 1)) R)) (B ⊗ₖ C1 kA kB)
      (C ⊗ₖ C1 kB kA) (D ⊗ₖ C1 kB kB + SB ⊗ₖ (1 : Matrix (Fin (kB + 1)) (Fin (kB + 1)) R)) := by
    simp only [P, M, Pinv, EA, EB, C1, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_add, Matrix.add_mul]
    congr 1 <;> simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      clusterElim_mul_inv, clusterElim_ones_mul_inv]
  let Rmat := Matrix.reindex e e (P * M * Pinv)
  have hre_PM : Rmat = Matrix.fromBlocks
      (Matrix.fromBlocks (SA + ((kA + 1 : ℕ) : R) • A) (((kB + 1 : ℕ) : R) • B)
        (((kA + 1 : ℕ) : R) • C) (SB + ((kB + 1 : ℕ) : R) • D)) Rmat.toBlocks₁₂ 0
      (Matrix.blockDiagonal (Sum.elim (fun _ : Fin kA ↦ SA) (fun _ : Fin kB ↦ SB))) := by
    ext (x | ⟨a, i⟩) (y | ⟨a', i'⟩)
    · rcases x with a | b <;> rcases y with a' | b' <;>
        simp [Rmat, hblk, C1, e, Matrix.fromBlocks, mul_comm, add_comm]
    · rfl
    · rcases i with i | j <;> rcases y with a' | b' <;>
        simp [Rmat, hblk, C1, e, Matrix.fromBlocks, Fin.succ_ne_zero]
    · rcases i with i | j <;> rcases i' with i' | j'
      · by_cases hi : i = i' <;> simp [Rmat, hblk, C1, e, Matrix.fromBlocks,
          Matrix.blockDiagonal_apply, Fin.succ_ne_zero, hi]
      · simp [Rmat, hblk, C1, e, Matrix.fromBlocks, Matrix.blockDiagonal_apply]
      · simp [Rmat, hblk, C1, e, Matrix.fromBlocks, Matrix.blockDiagonal_apply]
      · by_cases hj : j = j' <;> simp [Rmat, hblk, C1, e, Matrix.fromBlocks,
          Matrix.blockDiagonal_apply, Fin.succ_ne_zero, hj]
  rw [hdetM, ← Matrix.det_reindex_self e]; change Rmat.det = _
  rw [hre_PM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]; ring

/-- Kronecker rank-one update determinant formula over any commutative ring: for $k \ge 1$ and
$A, B : \mathrm{Matrix}\,(\mathrm{Fin}\,2)\,(\mathrm{Fin}\,2)\,R$,
$\det(A \otimes \mathbf{1}_{k \times k} + B \otimes I_k) = (\det B)^{k - 1} \det(B + k A)$. -/
theorem det_kronecker_allOnes_add_kronecker_one {k : ℕ} (hk : 1 ≤ k) {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (A ⊗ₖ Matrix.of (fun _ _ : Fin k ↦ (1 : R)) +
        B ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)).det = B.det ^ (k - 1) * (B + (k : R) • A).det := by
  have h := det_twoCluster_abstract hk (le_refl 1) A 0 0 0 B 1
  simpa only [Matrix.zero_kronecker, zero_add, Matrix.one_kronecker_one, Matrix.det_one,
    Nat.sub_self, pow_zero, mul_one, smul_zero, add_zero, Matrix.det_fromBlocks_zero₂₁] using h

/-- Characteristic determinant factorization for `twoClusterJacobian`: for $N_A \ge 1, N_B \ge 1$,
$\det(\mathcal{J} - \mu I) = \det(\mathcal{S}^A - \mu I_2)^{N_A - 1}
\det(\mathcal{S}^B - \mu I_2)^{N_B - 1} \det(\mathcal{J}_M - \mu I_4)$. -/
theorem det_twoClusterJacobian_sub_smul_one {N_A N_B : ℕ} (hA : 1 ≤ N_A) (hB : 1 ≤ N_B)
    (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B μ : ℝ) :
    (twoClusterJacobian N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1).det =
      (twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1).det ^ (N_A - 1) *
      (twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1).det ^ (N_B - 1) *
      (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1).det := by
  let A := twoClusterA N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_A
  let B := twoClusterB N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
  let C := twoClusterC N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
  let D := twoClusterD N_A N_B ε H₁ H₂ H₃ H₄ H₅ H₆ Ψ_B
  let SA := twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1
  let SB := twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1
  let e : (Fin N_A ⊕ Fin N_B) ⊕ (Fin N_A ⊕ Fin N_B) ≃ (Fin 2 × Fin N_A) ⊕ (Fin 2 × Fin N_B) :=
    { toFun := fun s ↦ match s with
        | Sum.inl (Sum.inl i) => Sum.inl (0, i) | Sum.inl (Sum.inr j) => Sum.inr (0, j)
        | Sum.inr (Sum.inl i) => Sum.inl (1, i) | Sum.inr (Sum.inr j) => Sum.inr (1, j)
      invFun := fun s ↦ match s with
        | Sum.inl (a, i) => if a = 0 then Sum.inl (Sum.inl i) else Sum.inr (Sum.inl i)
        | Sum.inr (b, j) => if b = 0 then Sum.inl (Sum.inr j) else Sum.inr (Sum.inr j)
      left_inv := fun s ↦ by rcases s with (i | j) | (i | j) <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨a, _⟩ | ⟨b, _⟩ <;> [fin_cases a; fin_cases b] <;> rfl }
  have hre : Matrix.reindex e e
      (twoClusterJacobian N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1) = Matrix.fromBlocks
        (A ⊗ₖ Matrix.of (fun _ _ : Fin N_A ↦ (1 : ℝ)) +
          SA ⊗ₖ (1 : Matrix (Fin N_A) (Fin N_A) ℝ))
        (B ⊗ₖ Matrix.of (fun _ : Fin N_A ↦ fun _ : Fin N_B ↦ (1 : ℝ)))
        (C ⊗ₖ Matrix.of (fun _ : Fin N_B ↦ fun _ : Fin N_A ↦ (1 : ℝ)))
        (D ⊗ₖ Matrix.of (fun _ _ : Fin N_B ↦ (1 : ℝ)) +
          SB ⊗ₖ (1 : Matrix (Fin N_B) (Fin N_B) ℝ)) := by
    have hb1 := twoClusterJacBlock1_eq N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    have hb2 := twoClusterJacBlock2_eq N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    have hb3 := twoClusterJacBlock3_eq N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    have hb4 := twoClusterJacBlock4_eq N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    ext (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩)
    · by_cases hij : i = j <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.reindex_apply, twoClusterJacobian_def, hb1, hb2, hb3, hb4, e, hij, A, SA] <;>
        ring
    · fin_cases a <;> fin_cases b <;>
        simp [Matrix.reindex_apply, twoClusterJacobian_def, hb1, hb2, hb3, hb4, e, B]
    · fin_cases a <;> fin_cases b <;>
        simp [Matrix.reindex_apply, twoClusterJacobian_def, hb1, hb2, hb3, hb4, e, C]
    · by_cases hij : i = j <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.reindex_apply, twoClusterJacobian_def, hb1, hb2, hb3, hb4, e, hij, D, SB] <;>
        ring
  rw [← Matrix.det_reindex_self e, hre, det_twoCluster_abstract hA hB A B C D SA SB]
  congr 1; congr 1; ext (a | b) (c | d)
  · by_cases hac : a = c <;> simp [twoClusterJM_def, SA, A, Matrix.fromBlocks, hac]; ring
  · simp [twoClusterJM_def, B, Matrix.fromBlocks]
  · simp [twoClusterJM_def, C, Matrix.fromBlocks]
  · by_cases hbd : b = d <;> simp [twoClusterJM_def, SB, D, Matrix.fromBlocks, hbd]; ring

/-- Characteristic determinant factorization for `plJacobian` on $\mathrm{Fin}\,(N_A + N_B)$ at a
two-cluster state. -/
theorem det_plJacobian_twoCluster_sub_smul_one {N_A N_B : ℕ} (hA : 1 ≤ N_A) (hB : 1 ≤ N_B)
    (κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B μ : ℝ) :
    (plJacobian κ ε (globalCoupling (N_A + N_B)) H₁ H₂ H₃ H₄ H₅ H₆
        (twoClusterPhase N_A N_B χ ∘ finSumFinEquiv.symm)
        (twoClusterIso N_A N_B Ψ_A Ψ_B ∘ finSumFinEquiv.symm) - μ • 1).det =
      (twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1).det ^ (N_A - 1) *
      (twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1).det ^ (N_B - 1) *
      (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1).det := by
  let e := (Equiv.sumCongr (@finSumFinEquiv N_A N_B) (@finSumFinEquiv N_A N_B)).symm
  rw [← Matrix.det_reindex_self e]
  have hre : Matrix.reindex e e
      (plJacobian κ ε (globalCoupling (N_A + N_B)) H₁ H₂ H₃ H₄ H₅ H₆
          (twoClusterPhase N_A N_B χ ∘ finSumFinEquiv.symm)
          (twoClusterIso N_A N_B Ψ_A Ψ_B ∘ finSumFinEquiv.symm) - μ • 1) =
      twoClusterJacobian N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B - μ • 1 := by
    rw [← plJacobian_reindex_eq_twoClusterJacobian]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [e, hij]
  rw [hre]; exact det_twoClusterJacobian_sub_smul_one hA hB κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B μ

end TwoClusterJacobian

end Papers.arxiv_2310_02725
