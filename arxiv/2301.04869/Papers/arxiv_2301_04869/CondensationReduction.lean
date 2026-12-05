module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Michel Schanen, Sungho
   Shin, Daniel Adrian Maldonado, Mihai Anitescu, "Parallel Interior-Point Solver for
   Block-Structured Nonlinear Programs on SIMD/GPU Architectures", arXiv:2301.04869,
   https://arxiv.org/abs/2301.04869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04869.KKTArrowhead
public import PaperLib.Optimization.LinearProgramming.BlockAngular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Condensation, Schur-Complement Reduction, and Joint Non-Vacuity

Formalization of Section 2.3 of Pacaud, Schanen, Shin, Maldonado, and Anitescu, *"Parallel
Interior-Point Solver for Block-Structured Nonlinear Programs on SIMD/GPU Architectures"*
(`arXiv:2301.04869`, 2023-01-12) inside `namespace Papers.arxiv_2301_04869`:

1. **Condensation step**:
   - `condensedMatrix` (`K := W + Hᵀ Σ_s H`), `condensedRhs` (`r₁ + Hᵀ (Σ_s r₄ - r₂)`),
     `recoverPz`, `recoverPs`, and `IsCondensedKKTSol` for `\eqref{eq:kkt:condensed}`.
   - `isAugmentedKKTSol_iff_isCondensedKKTSol`: exact equivalence between
     `\eqref{eq:kkt:augmented}` and `\eqref{eq:kkt:condensed}` whenever `∀ p, sigS p ≠ 0`.
2. **Block-angular structure of the condensed matrix**:
   - `condensedXX`, `condensedXU`, `condensedUX`, `condensedUUi`, `condensedUU`, and
     `condensedMatrix_block` (plus `condensedMatrix_add_diag_block` for `K̃ = K + Σ_p`).
   - Symmetry results `isSymm_condensedMatrix`, `BlockNLP.isSymm_condensedMatrix`,
     `isSymm_condensedXX`, `isSymm_condensedUU`, and `condensedUX_eq_transpose_condensedXU`.
3. **Schur-complement reduction and `Σ_p` erratum**:
   - `reductionMatrix` (`Z`), `reducedMatrix` (`Zᵀ K̃ Z`), `reducedRhs`, `recoverPx`, `recoverPy`,
     `condensedDiagBlock`, `condensedDiagBlockInv`, and `condensedLinkBlock`.
   - `condensedDiagBlock_isBlockInvertible` (Eq. `\eqref{eq:proof:invertiblematrix}`),
     `schurComplement_condensedBlock_eq_reducedMatrix`, `isSymm_schurComplement_condensedBlock`
     via `LinearProgramming.isSymm_schurComplement`, and `isSymm_reducedMatrix`.
   - `isCondensedKKTSol_iff_blockAngularSol` and `isCondensedKKTSol_iff_reduced` via
     `LinearProgramming.schurComplement_system_iff`.
   - `exists_counterexample_paperCondensedUnperturbed_ne_condensed` disproving the unperturbed
     `\S2.3.2` / `\eqref{eq:kkt:reduced}` / `\eqref{eq:kkt:blockangularcondensed}` equations that
     drop `Σ_p` from `K + Σ_p`.
4. **Joint intended-domain non-vacuity witness**:
   - `hasLICQ_slackedProgram_of_pos_of_isUnit` and
     `exists_joint_nonvacuity_nonlinear_two_two_one_two` constructing an explicit nonlinear `C^∞`
     `BlockNLP 2 2 1 2` instance simultaneously satisfying `HasLICQ` on `slackedProgram`,
     `IsHomotopyKKT`, strictly positive barrier scalings, and invertible `blockEqJacX`.

## Main declarations

- `condensedMatrix`, `condensedRhs`, `recoverPz`, `recoverPs`, `IsCondensedKKTSol`,
  `isAugmentedKKTSol_iff_isCondensedKKTSol`.
- `condensedXX`, `condensedXU`, `condensedUX`, `condensedUUi`, `condensedUU`,
  `condensedMatrix_block`, `condensedMatrix_add_diag_block`, `isSymm_condensedMatrix`,
  `BlockNLP.isSymm_condensedMatrix`.
- `reductionMatrix`, `reducedMatrix`, `reducedRhs`, `recoverPx`, `recoverPy`,
  `condensedDiagBlock`, `condensedDiagBlockInv`, `condensedLinkBlock`,
  `condensedDiagBlock_isBlockInvertible`, `schurComplement_condensedBlock_eq_reducedMatrix`,
  `isSymm_schurComplement_condensedBlock`, `isSymm_reducedMatrix`,
  `isCondensedKKTSol_iff_blockAngularSol`, `isCondensedKKTSol_iff_reduced`,
  `exists_counterexample_paperCondensedUnperturbed_ne_condensed`.
- `hasLICQ_slackedProgram_of_pos_of_isUnit`,
  `exists_joint_nonvacuity_nonlinear_two_two_one_two`.

## Source correspondence

- `main.tex` (`arXiv:2301.04869`, Section 2.3, lines 440–693):
  - Eq. `\eqref{eq:kkt:condensed}` and Proposition `\ref{prop:condensed}` (lines 468–500):
    `condensedMatrix`, `condensedRhs`, `recoverPz`, `recoverPs`, `IsCondensedKKTSol`,
    `isAugmentedKKTSol_iff_isCondensedKKTSol`.
  - Eq. `\eqref{eq:k_arrowhead}` (lines 507–527): `condensedXX`, `condensedXU`, `condensedUX`,
    `condensedUUi`, `condensedUU`, `condensedMatrix_block`, `isSymm_condensedMatrix`.
  - Reduction step, Proposition `\ref{prop:reduction}`, Eq. `\eqref{eq:kkt:reduced}`,
    `\eqref{eq:kkt:blockangularcondensed}`, and `\eqref{eq:proof:invertiblematrix}`
    (lines 537–683): `reductionMatrix`, `reducedMatrix`, `reducedRhs`, `recoverPx`, `recoverPy`,
    `condensedDiagBlock`, `condensedDiagBlockInv`, `condensedLinkBlock`,
    `condensedDiagBlock_isBlockInvertible`, `schurComplement_condensedBlock_eq_reducedMatrix`,
    `isCondensedKKTSol_iff_blockAngularSol`, `isCondensedKKTSol_iff_reduced`,
    `exists_counterexample_paperCondensedUnperturbed_ne_condensed`.

## Formalization Notes

- Section 2.3.2 (`main.tex` lines 537–546), Proposition 2.3 (`\eqref{eq:kkt:reduced}`,
  lines 581–595), and `\eqref{eq:kkt:blockangularcondensed}`–Proposition 2.4 (lines 618–682)
  drop the primal barrier diagonal perturbation `Σ_p` (`Σ_{x_i}`, `Σ_u`) from `K + Σ_p`,
  writing `K_{x_i x_i}`, `K_{uu}`, and `Zᵀ K Z` rather than `K̃_{x_i x_i} = K_{x_i x_i} + Σ_{x_i}`,
  `K̃_{uu} = K_{uu} + Σ_u`, and `Zᵀ (K + Σ_p) Z`. (Line 542 also prints `(G_u^1)ᵀ` in the
  final column instead of `(G_u^N)ᵀ`.) Disproved on `N = 1, nx = 1, nu = 1, m = 1` in
  `exists_counterexample_paperCondensedUnperturbed_ne_condensed` and repaired in
  `isCondensedKKTSol_iff_reduced` and `schurComplement_condensedBlock_eq_reducedMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2301_04869

open Matrix Optimization
open scoped BigOperators

/-! ### 1. Condensation Step -/

section Condensation

/-- Condensed Hessian-like matrix `K := W + Hᵀ * diag(sigS) * H`. -/
def condensedMatrix {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ) (sigS : Fin N × Fin m → ℝ) :
    Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ :=
  W + Hᵀ * Matrix.diagonal sigS * H

theorem condensedMatrix_def {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ) (sigS : Fin N × Fin m → ℝ) :
    condensedMatrix W H sigS = W + Hᵀ * Matrix.diagonal sigS * H := rfl

@[simp, grind =] theorem condensedMatrix_apply {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ) (sigS : Fin N × Fin m → ℝ)
    (a b : BlockFullVar N nx nu) :
    condensedMatrix W H sigS a b = W a b + (Hᵀ * Matrix.diagonal sigS * H) a b := rfl

/-- Condensed right-hand side `r₁ + Hᵀ *ᵥ (diag(sigS) *ᵥ r₄ - r₂)`. -/
def condensedRhs {N nx nu m : ℕ} (r1 : BlockFullVar N nx nu → ℝ) (r2 r4 : Fin N × Fin m → ℝ)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ) (sigS : Fin N × Fin m → ℝ) :
    BlockFullVar N nx nu → ℝ := r1 + Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2)

theorem condensedRhs_def {N nx nu m : ℕ} (r1 : BlockFullVar N nx nu → ℝ)
    (r2 r4 : Fin N × Fin m → ℝ) (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (sigS : Fin N × Fin m → ℝ) :
    condensedRhs r1 r2 r4 H sigS = r1 + Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2) := rfl

@[simp, grind =] theorem condensedRhs_apply {N nx nu m : ℕ} (r1 : BlockFullVar N nx nu → ℝ)
    (r2 r4 : Fin N × Fin m → ℝ) (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (sigS : Fin N × Fin m → ℝ) (a : BlockFullVar N nx nu) :
    condensedRhs r1 r2 r4 H sigS a = r1 a + (Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2)) a := rfl

/-- Recovery formula for inequality multipliers `p_z = diag(sigS) *ᵥ (H *ᵥ p_d + r₄) - r₂`. -/
def recoverPz {N nx nu m : ℕ} (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (sigS r2 r4 : Fin N × Fin m → ℝ) (pd : BlockFullVar N nx nu → ℝ) : Fin N × Fin m → ℝ :=
  Matrix.diagonal sigS *ᵥ (H *ᵥ pd + r4) - r2

theorem recoverPz_def {N nx nu m : ℕ} (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (sigS r2 r4 : Fin N × Fin m → ℝ) (pd : BlockFullVar N nx nu → ℝ) :
    recoverPz H sigS r2 r4 pd = Matrix.diagonal sigS *ᵥ (H *ᵥ pd + r4) - r2 := rfl

@[simp, grind =] theorem recoverPz_apply {N nx nu m : ℕ}
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (sigS r2 r4 : Fin N × Fin m → ℝ) (pd : BlockFullVar N nx nu → ℝ) (p : Fin N × Fin m) :
    recoverPz H sigS r2 r4 pd p = sigS p * ((H *ᵥ pd) p + r4 p) - r2 p := by
  simp [recoverPz_def, Matrix.mulVec_diagonal]

/-- Recovery formula for slack steps `p_s = -(diag(sigS))⁻¹ *ᵥ (r₂ + p_z)`. -/
noncomputable def recoverPs {N m : ℕ} (sigS r2 pz : Fin N × Fin m → ℝ) : Fin N × Fin m → ℝ :=
  -((Matrix.diagonal sigS)⁻¹ *ᵥ (r2 + pz))

theorem recoverPs_def {N m : ℕ} (sigS r2 pz : Fin N × Fin m → ℝ) :
    recoverPs sigS r2 pz = -((Matrix.diagonal sigS)⁻¹ *ᵥ (r2 + pz)) := rfl

private lemma diagonal_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ p, d p ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun p ↦ (d p)⁻¹) := by
  apply Matrix.inv_eq_right_inv; ext p q; rw [Matrix.diagonal_mul_diagonal]
  by_cases hpq : p = q
  · subst hpq; simp [mul_inv_cancel₀ (hd p)]
  · simp [Matrix.one_apply_ne hpq, hpq]

theorem recoverPs_eq_diagonal_inv {N m : ℕ} (sigS : Fin N × Fin m → ℝ)
    (hsigS : ∀ p, sigS p ≠ 0) (r2 pz : Fin N × Fin m → ℝ) :
    recoverPs sigS r2 pz = -(Matrix.diagonal (fun p ↦ (sigS p)⁻¹) *ᵥ (r2 + pz)) := by
  rw [recoverPs_def, diagonal_inv_eq sigS hsigS]

@[simp, grind =] theorem recoverPs_apply {N m : ℕ} (sigS r2 pz : Fin N × Fin m → ℝ)
    (p : Fin N × Fin m) : recoverPs sigS r2 pz p = -((Matrix.diagonal sigS)⁻¹ *ᵥ (r2 + pz)) p := rfl

/-- Condensed linear KKT system:
`(K + diag(sigP)) *ᵥ p_d + Gᵀ *ᵥ p_y = -rhat₁` and `G *ᵥ p_d = -rhat₃`. -/
def IsCondensedKKTSol {N nx nu : ℕ}
    (K : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (sigP : BlockFullVar N nx nu → ℝ) (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (rhat1 : BlockFullVar N nx nu → ℝ) (rhat3 : Fin N × Fin nx → ℝ)
    (pd : BlockFullVar N nx nu → ℝ) (py : Fin N × Fin nx → ℝ) : Prop :=
  (K + Matrix.diagonal sigP) *ᵥ pd + Gᵀ *ᵥ py = -rhat1 ∧ G *ᵥ pd = -rhat3

theorem isCondensedKKTSol_def {N nx nu : ℕ}
    (K : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (sigP : BlockFullVar N nx nu → ℝ) (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (rhat1 : BlockFullVar N nx nu → ℝ) (rhat3 : Fin N × Fin nx → ℝ)
    (pd : BlockFullVar N nx nu → ℝ) (py : Fin N × Fin nx → ℝ) :
    IsCondensedKKTSol K sigP G rhat1 rhat3 pd py =
      ((K + Matrix.diagonal sigP) *ᵥ pd + Gᵀ *ᵥ py = -rhat1 ∧ G *ᵥ pd = -rhat3) := rfl

@[simp, grind =] theorem isCondensedKKTSol_iff {N nx nu : ℕ}
    (K : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (sigP : BlockFullVar N nx nu → ℝ) (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (rhat1 : BlockFullVar N nx nu → ℝ) (rhat3 : Fin N × Fin nx → ℝ)
    (pd : BlockFullVar N nx nu → ℝ) (py : Fin N × Fin nx → ℝ) :
    IsCondensedKKTSol K sigP G rhat1 rhat3 pd py ↔
      (K + Matrix.diagonal sigP) *ᵥ pd + Gᵀ *ᵥ py = -rhat1 ∧ G *ᵥ pd = -rhat3 := Iff.rfl

/-- Exact equivalence between the augmented KKT system and the condensed KKT system together
with the `p_z` and `p_s` recovery equations when `sigS` has nonzero entries. -/
theorem isAugmentedKKTSol_iff_isCondensedKKTSol {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (sigP : BlockFullVar N nx nu → ℝ) (sigS : Fin N × Fin m → ℝ) (hsigS : ∀ p, sigS p ≠ 0)
    (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (r1 : BlockFullVar N nx nu → ℝ) (r2 : Fin N × Fin m → ℝ)
    (r3 : Fin N × Fin nx → ℝ) (r4 : Fin N × Fin m → ℝ)
    (pd : BlockFullVar N nx nu → ℝ) (ps : Fin N × Fin m → ℝ)
    (py : Fin N × Fin nx → ℝ) (pz : Fin N × Fin m → ℝ) :
    IsAugmentedKKTSol W sigP sigS G H r1 r2 r3 r4 pd ps py pz ↔
      IsCondensedKKTSol (condensedMatrix W H sigS) sigP G
        (condensedRhs r1 r2 r4 H sigS) r3 pd py ∧
      pz = recoverPz H sigS r2 r4 pd ∧ ps = recoverPs sigS r2 pz := by
  have hdiag_inv : Matrix.diagonal sigS * (Matrix.diagonal sigS)⁻¹ = 1 := by
    rw [diagonal_inv_eq sigS hsigS]; ext p q; rw [Matrix.diagonal_mul_diagonal]
    by_cases hpq : p = q <;> [ (subst hpq; simp [mul_inv_cancel₀ (hsigS p)]) ;
      simp [Matrix.one_apply_ne hpq, hpq] ]
  have hinv_diag : (Matrix.diagonal sigS)⁻¹ * Matrix.diagonal sigS = 1 := by
    rw [diagonal_inv_eq sigS hsigS]; ext p q; rw [Matrix.diagonal_mul_diagonal]
    by_cases hpq : p = q <;> [ (subst hpq; simp [inv_mul_cancel₀ (hsigS p)]) ;
      simp [Matrix.one_apply_ne hpq, hpq] ]
  have hH_split : (Hᵀ * Matrix.diagonal sigS * H) *ᵥ pd +
      Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2) =
      Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ (H *ᵥ pd + r4) - r2) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    congr 1; rw [Matrix.mulVec_add]; abel
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hps_neg : ps = -(H *ᵥ pd + r4) := by
      ext p; have := congr_fun h4 p; simp only [Pi.add_apply, Pi.neg_apply] at this ⊢; linarith
    have hpz_rec : pz = recoverPz H sigS r2 r4 pd := by
      have h2' : pz = -r2 - Matrix.diagonal sigS *ᵥ ps := eq_sub_of_add_eq' h2
      rw [recoverPz_def, h2', hps_neg, Matrix.mulVec_neg]; abel
    have hps_rec : ps = recoverPs sigS r2 pz := by
      rw [recoverPs_def]
      have h2' : Matrix.diagonal sigS *ᵥ ps = -(r2 + pz) := by
        ext p; have := congr_fun h2 p; simp only [Pi.add_apply, Pi.neg_apply] at this ⊢; linarith
      calc ps = ((Matrix.diagonal sigS)⁻¹ * Matrix.diagonal sigS) *ᵥ ps := by
            rw [hinv_diag, Matrix.one_mulVec]
        _ = (Matrix.diagonal sigS)⁻¹ *ᵥ (Matrix.diagonal sigS *ᵥ ps) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = -((Matrix.diagonal sigS)⁻¹ *ᵥ (r2 + pz)) := by rw [h2', Matrix.mulVec_neg]
    refine ⟨⟨?_, h3⟩, hpz_rec, hps_rec⟩
    rw [condensedMatrix_def, condensedRhs_def, add_right_comm W, Matrix.add_mulVec]
    have h1' : (W + Matrix.diagonal sigP) *ᵥ pd + Gᵀ *ᵥ py = -r1 - Hᵀ *ᵥ pz :=
      eq_sub_of_add_eq h1
    rw [add_right_comm ((W + Matrix.diagonal sigP) *ᵥ pd), h1', hpz_rec, recoverPz_def, ← hH_split]
    abel
  · rintro ⟨⟨hc1, hc3⟩, hpz, hps⟩
    have h2 : Matrix.diagonal sigS *ᵥ ps + pz = -r2 := by
      rw [hps, recoverPs_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hdiag_inv,
        Matrix.one_mulVec]; abel
    have h4 : H *ᵥ pd + ps = -r4 := by
      have hpz_add : r2 + pz = Matrix.diagonal sigS *ᵥ (H *ᵥ pd + r4) := by
        rw [hpz, recoverPz_def]; abel
      rw [hps, recoverPs_def, hpz_add, Matrix.mulVec_mulVec, hinv_diag, Matrix.one_mulVec]; abel
    have h1 : (W + Matrix.diagonal sigP) *ᵥ pd + Gᵀ *ᵥ py + Hᵀ *ᵥ pz = -r1 := by
      rw [condensedMatrix_def, condensedRhs_def, add_right_comm W, Matrix.add_mulVec] at hc1
      rw [hpz, recoverPz_def, ← hH_split]
      calc (W + Matrix.diagonal sigP) *ᵥ pd + Gᵀ *ᵥ py +
            ((Hᵀ * Matrix.diagonal sigS * H) *ᵥ pd + Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2))
          = ((W + Matrix.diagonal sigP) *ᵥ pd + (Hᵀ * Matrix.diagonal sigS * H) *ᵥ pd +
              Gᵀ *ᵥ py) + Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2) := by abel
        _ = -(r1 + Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2)) +
              Hᵀ *ᵥ (Matrix.diagonal sigS *ᵥ r4 - r2) := by rw [hc1]
        _ = -r1 := by abel
    exact ⟨h1, h2, hc3, h4⟩

end Condensation

/-! ### 2. Block-Angular Structure and Symmetry of the Condensed Matrix -/

section CondensedBlocks

/-- State-state condensed block `K_{x_i x_i} := W_{x_i x_i} + (H_x^i)ᵀ * diag(sigS_i) * H_x^i`. -/
def condensedXX {nx m : ℕ} (Wxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigS : Fin m → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Wxx + Hxᵀ * Matrix.diagonal sigS * Hx

theorem condensedXX_def {nx m : ℕ} (Wxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigS : Fin m → ℝ) :
    condensedXX Wxx Hx sigS = Wxx + Hxᵀ * Matrix.diagonal sigS * Hx := rfl

@[simp, grind =] theorem condensedXX_apply {nx m : ℕ} (Wxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigS : Fin m → ℝ) (j₁ j₂ : Fin nx) :
    condensedXX Wxx Hx sigS j₁ j₂ = Wxx j₁ j₂ + (Hxᵀ * Matrix.diagonal sigS * Hx) j₁ j₂ := rfl

/-- State-control condensed block `K_{x_i u} := W_{x_i u} + (H_x^i)ᵀ * diag(sigS_i) * H_u^i`. -/
def condensedXU {nx nu m : ℕ} (Wxu : Matrix (Fin nx) (Fin nu) ℝ) (Hx : Matrix (Fin m) (Fin nx) ℝ)
    (Hu : Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin m → ℝ) : Matrix (Fin nx) (Fin nu) ℝ :=
  Wxu + Hxᵀ * Matrix.diagonal sigS * Hu

theorem condensedXU_def {nx nu m : ℕ} (Wxu : Matrix (Fin nx) (Fin nu) ℝ)
    (Hx : Matrix (Fin m) (Fin nx) ℝ) (Hu : Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin m → ℝ) :
    condensedXU Wxu Hx Hu sigS = Wxu + Hxᵀ * Matrix.diagonal sigS * Hu := rfl

@[simp, grind =] theorem condensedXU_apply {nx nu m : ℕ} (Wxu : Matrix (Fin nx) (Fin nu) ℝ)
    (Hx : Matrix (Fin m) (Fin nx) ℝ) (Hu : Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin m → ℝ)
    (j : Fin nx) (k : Fin nu) :
    condensedXU Wxu Hx Hu sigS j k = Wxu j k + (Hxᵀ * Matrix.diagonal sigS * Hu) j k := rfl

/-- Control-state condensed block `K_{u x_i} := W_{u x_i} + (H_u^i)ᵀ * diag(sigS_i) * H_x^i`. -/
def condensedUX {nx nu m : ℕ} (Wux : Matrix (Fin nu) (Fin nx) ℝ) (Hu : Matrix (Fin m) (Fin nu) ℝ)
    (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigS : Fin m → ℝ) : Matrix (Fin nu) (Fin nx) ℝ :=
  Wux + Huᵀ * Matrix.diagonal sigS * Hx

theorem condensedUX_def {nx nu m : ℕ} (Wux : Matrix (Fin nu) (Fin nx) ℝ)
    (Hu : Matrix (Fin m) (Fin nu) ℝ) (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigS : Fin m → ℝ) :
    condensedUX Wux Hu Hx sigS = Wux + Huᵀ * Matrix.diagonal sigS * Hx := rfl

@[simp, grind =] theorem condensedUX_apply {nx nu m : ℕ} (Wux : Matrix (Fin nu) (Fin nx) ℝ)
    (Hu : Matrix (Fin m) (Fin nu) ℝ) (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigS : Fin m → ℝ)
    (k : Fin nu) (j : Fin nx) :
    condensedUX Wux Hu Hx sigS k j = Wux k j + (Huᵀ * Matrix.diagonal sigS * Hx) k j := rfl

/-- Per-scenario control-control contribution `K_{uu}^i := (H_u^i)ᵀ * diag(sigS_i) * H_u^i`. -/
def condensedUUi {nu m : ℕ} (Hu : Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin m → ℝ) :
    Matrix (Fin nu) (Fin nu) ℝ := Huᵀ * Matrix.diagonal sigS * Hu

theorem condensedUUi_def {nu m : ℕ} (Hu : Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin m → ℝ) :
    condensedUUi Hu sigS = Huᵀ * Matrix.diagonal sigS * Hu := rfl

@[simp, grind =] theorem condensedUUi_apply {nu m : ℕ} (Hu : Matrix (Fin m) (Fin nu) ℝ)
    (sigS : Fin m → ℝ) (k₁ k₂ : Fin nu) :
    condensedUUi Hu sigS k₁ k₂ = (Huᵀ * Matrix.diagonal sigS * Hu) k₁ k₂ := rfl

/-- Control-control condensed block `K_{uu} := W_{uu} + ∑ i, (H_u^i)ᵀ * diag(sigS_i) * H_u^i`. -/
def condensedUU {N nu m : ℕ} (Wuu : Matrix (Fin nu) (Fin nu) ℝ)
    (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin N → Fin m → ℝ) :
    Matrix (Fin nu) (Fin nu) ℝ := Wuu + ∑ i : Fin N, condensedUUi (Hu i) (sigS i)

theorem condensedUU_def {N nu m : ℕ} (Wuu : Matrix (Fin nu) (Fin nu) ℝ)
    (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin N → Fin m → ℝ) :
    condensedUU Wuu Hu sigS = Wuu + ∑ i : Fin N, condensedUUi (Hu i) (sigS i) := rfl

@[simp, grind =] theorem condensedUU_apply {N nu m : ℕ} (Wuu : Matrix (Fin nu) (Fin nu) ℝ)
    (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin N → Fin m → ℝ) (k₁ k₂ : Fin nu) :
    condensedUU Wuu Hu sigS k₁ k₂ =
      Wuu k₁ k₂ + ∑ i : Fin N, condensedUUi (Hu i) (sigS i) k₁ k₂ := by
  simp [condensedUU_def, Matrix.sum_apply]

private lemma transpose_mul_diag_mul {p q r : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix q p ℝ) (d : q → ℝ) (B : Matrix q r ℝ) (a : p) (b : r) :
    (Aᵀ * Matrix.diagonal d * B) a b = ∑ x : q, A x a * d x * B x b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [mul_assoc]
  · intro y _ hy; simp [hy]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Block-angular decomposition of `condensedMatrix W H (Function.uncurry sigS)`:
diagonal blocks `K_{x_i x_i}` (`0` for `i₁ ≠ i₂`), borders `K_{x_i u}`, `K_{u x_i}`, and
`K_{uu} = W_{uu} + ∑ i, (H_u^i)ᵀ * diag(sigS_i) * H_u^i`. -/
theorem condensedMatrix_block {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (Wxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Wxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Wux : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (Wuu : Matrix (Fin nu) (Fin nu) ℝ)
    (hW_xx : ∀ i₁ i₂ j₁ j₂,
      W (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) = if i₁ = i₂ then Wxx i₁ j₁ j₂ else 0)
    (hW_xu : ∀ i j k, W (Sum.inl (i, j)) (Sum.inr k) = Wxu i j k)
    (hW_ux : ∀ k i j, W (Sum.inr k) (Sum.inl (i, j)) = Wux i k j)
    (hW_uu : ∀ k₁ k₂, W (Sum.inr k₁) (Sum.inr k₂) = Wuu k₁ k₂)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (Hx : Fin N → Matrix (Fin m) (Fin nx) ℝ) (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ)
    (hH_x : ∀ i₁ r i₂ j, H (i₁, r) (Sum.inl (i₂, j)) = if i₂ = i₁ then Hx i₁ r j else 0)
    (hH_u : ∀ i r k, H (i, r) (Sum.inr k) = Hu i r k) (sigS : Fin N → Fin m → ℝ) :
    (∀ i₁ i₂ j₁ j₂,
      condensedMatrix W H (Function.uncurry sigS) (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) =
        if i₁ = i₂ then condensedXX (Wxx i₁) (Hx i₁) (sigS i₁) j₁ j₂ else 0) ∧
    (∀ i j k,
      condensedMatrix W H (Function.uncurry sigS) (Sum.inl (i, j)) (Sum.inr k) =
        condensedXU (Wxu i) (Hx i) (Hu i) (sigS i) j k) ∧
    (∀ k i j,
      condensedMatrix W H (Function.uncurry sigS) (Sum.inr k) (Sum.inl (i, j)) =
        condensedUX (Wux i) (Hu i) (Hx i) (sigS i) k j) ∧
    (∀ k₁ k₂,
      condensedMatrix W H (Function.uncurry sigS) (Sum.inr k₁) (Sum.inr k₂) =
        condensedUU Wuu Hu sigS k₁ k₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ j₁ j₂
    rw [condensedMatrix_apply, hW_xx, transpose_mul_diag_mul, Fintype.sum_prod_type]
    simp_rw [hH_x, Function.uncurry_apply_pair]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_eq_single i₁] <;>
        [simp [condensedXX_apply, transpose_mul_diag_mul]; (intro i' _ hi'; simp [hi'.symm]);
          (intro hm; exact (hm (Finset.mem_univ _)).elim)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        zero_add]
      refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : i₁ = i'
      · subst h1; simp [Ne.symm hi]
      · simp [h1]
  · intro i j k
    rw [condensedMatrix_apply, hW_xu, transpose_mul_diag_mul, Fintype.sum_prod_type]
    simp_rw [hH_x, hH_u, Function.uncurry_apply_pair]
    rw [Finset.sum_eq_single i] <;>
      [simp [condensedXU_apply, transpose_mul_diag_mul]; (intro i' _ hi'; simp [hi'.symm]);
        (intro hm; exact (hm (Finset.mem_univ _)).elim)]
  · intro k i j
    rw [condensedMatrix_apply, hW_ux, transpose_mul_diag_mul, Fintype.sum_prod_type]
    simp_rw [hH_x, hH_u, Function.uncurry_apply_pair]
    rw [Finset.sum_eq_single i] <;>
      [simp [condensedUX_apply, transpose_mul_diag_mul]; (intro i' _ hi'; simp [hi'.symm]);
        (intro hm; exact (hm (Finset.mem_univ _)).elim)]
  · intro k₁ k₂
    rw [condensedMatrix_apply, hW_uu, transpose_mul_diag_mul, Fintype.sum_prod_type,
      condensedUU_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hH_u, Function.uncurry_apply_pair, condensedUUi_apply, transpose_mul_diag_mul]

/-- Adding the primal barrier diagonal `diag(sigX, sigU)` to any block-angular matrix `K` adds
`diag(sigX i)` to each `K_{x_i x_i}` block and `diag(sigU)` to `K_{uu}` while preserving the
off-diagonal borders. -/
theorem blockMatrix_add_diag {N nx nu : ℕ}
    (K : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (Kxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Kxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Kux : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (Kuu : Matrix (Fin nu) (Fin nu) ℝ)
    (hK_xx : ∀ i₁ i₂ j₁ j₂,
      K (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) = if i₁ = i₂ then Kxx i₁ j₁ j₂ else 0)
    (hK_xu : ∀ i j k, K (Sum.inl (i, j)) (Sum.inr k) = Kxu i j k)
    (hK_ux : ∀ k i j, K (Sum.inr k) (Sum.inl (i, j)) = Kux i k j)
    (hK_uu : ∀ k₁ k₂, K (Sum.inr k₁) (Sum.inr k₂) = Kuu k₁ k₂)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ) :
    (∀ i₁ i₂ j₁ j₂,
      (K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
          (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) =
        if i₁ = i₂ then (Kxx i₁ + Matrix.diagonal (sigX i₁)) j₁ j₂ else 0) ∧
    (∀ i j k, (K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
        (Sum.inl (i, j)) (Sum.inr k) = Kxu i j k) ∧
    (∀ k i j, (K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
        (Sum.inr k) (Sum.inl (i, j)) = Kux i k j) ∧
    (∀ k₁ k₂, (K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
        (Sum.inr k₁) (Sum.inr k₂) = (Kuu + Matrix.diagonal sigU) k₁ k₂) := by
  refine ⟨?_, fun _ _ _ ↦ by simp [Matrix.add_apply, hK_xu],
    fun _ _ _ ↦ by simp [Matrix.add_apply, hK_ux],
    fun _ _ ↦ by simp [Matrix.add_apply, hK_uu, Matrix.diagonal_apply]⟩
  intro i₁ i₂ j₁ j₂; rw [Matrix.add_apply, hK_xx, Matrix.diagonal_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp [Matrix.diagonal_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    have hne : (Sum.inl (i₁, j₁) : BlockFullVar N nx nu) ≠ Sum.inl (i₂, j₂) :=
      fun h ↦ hi (congr_arg Prod.fst (Sum.inl.inj h))
    simp [hne]

/-- Block-angular decomposition of `K̃ = condensedMatrix W H (Function.uncurry sigS) + Σ_p`,
adding `diag(sigX i)` to `K_{x_i x_i}` and `diag(sigU)` to `K_{uu}`. -/
theorem condensedMatrix_add_diag_block {N nx nu m : ℕ}
    (W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (Wxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Wxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Wux : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (Wuu : Matrix (Fin nu) (Fin nu) ℝ)
    (hW_xx : ∀ i₁ i₂ j₁ j₂,
      W (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) = if i₁ = i₂ then Wxx i₁ j₁ j₂ else 0)
    (hW_xu : ∀ i j k, W (Sum.inl (i, j)) (Sum.inr k) = Wxu i j k)
    (hW_ux : ∀ k i j, W (Sum.inr k) (Sum.inl (i, j)) = Wux i k j)
    (hW_uu : ∀ k₁ k₂, W (Sum.inr k₁) (Sum.inr k₂) = Wuu k₁ k₂)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ)
    (Hx : Fin N → Matrix (Fin m) (Fin nx) ℝ) (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ)
    (hH_x : ∀ i₁ r i₂ j, H (i₁, r) (Sum.inl (i₂, j)) = if i₂ = i₁ then Hx i₁ r j else 0)
    (hH_u : ∀ i r k, H (i, r) (Sum.inr k) = Hu i r k)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ) (sigS : Fin N → Fin m → ℝ) :
    (∀ i₁ i₂ j₁ j₂,
      (condensedMatrix W H (Function.uncurry sigS) +
          Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
          (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) =
        if i₁ = i₂ then
          (condensedXX (Wxx i₁) (Hx i₁) (sigS i₁) + Matrix.diagonal (sigX i₁)) j₁ j₂
        else 0) ∧
    (∀ i j k,
      (condensedMatrix W H (Function.uncurry sigS) +
          Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
          (Sum.inl (i, j)) (Sum.inr k) = condensedXU (Wxu i) (Hx i) (Hu i) (sigS i) j k) ∧
    (∀ k i j,
      (condensedMatrix W H (Function.uncurry sigS) +
          Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
          (Sum.inr k) (Sum.inl (i, j)) = condensedUX (Wux i) (Hu i) (Hx i) (sigS i) k j) ∧
    (∀ k₁ k₂,
      (condensedMatrix W H (Function.uncurry sigS) +
          Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
          (Sum.inr k₁) (Sum.inr k₂) = (condensedUU Wuu Hu sigS + Matrix.diagonal sigU) k₁ k₂) := by
  have hb := condensedMatrix_block W Wxx Wxu Wux Wuu hW_xx hW_xu hW_ux hW_uu H Hx Hu hH_x hH_u sigS
  exact blockMatrix_add_diag (condensedMatrix W H (Function.uncurry sigS))
    (fun i ↦ condensedXX (Wxx i) (Hx i) (sigS i))
    (fun i ↦ condensedXU (Wxu i) (Hx i) (Hu i) (sigS i))
    (fun i ↦ condensedUX (Wux i) (Hu i) (Hx i) (sigS i))
    (condensedUU Wuu Hu sigS) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 sigX sigU

/-- Symmetry of `condensedMatrix W H sigS` whenever `W` is symmetric. -/
theorem isSymm_condensedMatrix {N nx nu m : ℕ}
    {W : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ} (hW : W.IsSymm)
    (H : Matrix (Fin N × Fin m) (BlockFullVar N nx nu) ℝ) (sigS : Fin N × Fin m → ℝ) :
    (condensedMatrix W H sigS).IsSymm := by
  rw [Matrix.IsSymm, condensedMatrix_def, Matrix.transpose_add, hW.eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Symmetry of the condensed matrix formed from `P.lagrangianHessian` and `P.ineqJacobian`. -/
theorem BlockNLP.isSymm_condensedMatrix {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ)
    (y : Fin N → Fin nx → ℝ) (z : Fin N → Fin m → ℝ) (sigS : Fin N × Fin m → ℝ) :
    (condensedMatrix (P.lagrangianHessian x u y z) (P.ineqJacobian x u) sigS).IsSymm :=
  Papers.arxiv_2301_04869.isSymm_condensedMatrix (P.isSymm_lagrangianHessian x u y z) _ sigS

/-- Symmetry of the state-state condensed block `K_{x_i x_i}` when `W_{x_i x_i}` is symmetric. -/
theorem isSymm_condensedXX {nx m : ℕ} {Wxx : Matrix (Fin nx) (Fin nx) ℝ} (hWxx : Wxx.IsSymm)
    (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigSi : Fin m → ℝ) :
    (condensedXX Wxx Hx sigSi).IsSymm := by
  rw [Matrix.IsSymm, condensedXX_def, Matrix.transpose_add, hWxx.eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Symmetry of the control-control condensed block `K_{uu}` when `W_{uu}` is symmetric. -/
theorem isSymm_condensedUU {N nu m : ℕ} {Wuu : Matrix (Fin nu) (Fin nu) ℝ} (hWuu : Wuu.IsSymm)
    (Hu : Fin N → Matrix (Fin m) (Fin nu) ℝ) (sigS : Fin N → Fin m → ℝ) :
    (condensedUU Wuu Hu sigS).IsSymm := by
  rw [Matrix.IsSymm, condensedUU_def, Matrix.transpose_add, hWuu.eq, Matrix.transpose_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condensedUUi_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Block symmetry `K_{u x_i} = (K_{x_i u})ᵀ` whenever `W_{u x_i} = (W_{x_i u})ᵀ`. -/
theorem condensedUX_eq_transpose_condensedXU {nx nu m : ℕ}
    {Wux : Matrix (Fin nu) (Fin nx) ℝ} {Wxu : Matrix (Fin nx) (Fin nu) ℝ} (hW : Wux = Wxuᵀ)
    (Hu : Matrix (Fin m) (Fin nu) ℝ) (Hx : Matrix (Fin m) (Fin nx) ℝ) (sigSi : Fin m → ℝ) :
    condensedUX Wux Hu Hx sigSi = (condensedXU Wxu Hx Hu sigSi)ᵀ := by
  rw [condensedUX_def, condensedXU_def, Matrix.transpose_add, hW, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

end CondensedBlocks

/-! ### 3. Reduction Operator, Schur-Complement Equivalence, and `Σ_p` Erratum -/

section Reduction

/-- Reduction operator `Z : Matrix (BlockFullVar N nx nu) (Fin nu) ℝ` with state blocks
`-(G_x^i)⁻¹ G_u^i` and control block `I`. -/
def reductionMatrix {N nx nu : ℕ} (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) : Matrix (BlockFullVar N nx nu) (Fin nu) ℝ :=
  Matrix.of fun a k ↦ match a with
    | Sum.inl (i, j) => -(GxInv i * Gu i) j k
    | Sum.inr k' => if k' = k then 1 else 0

theorem reductionMatrix_def {N nx nu : ℕ} (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    reductionMatrix GxInv Gu = Matrix.of fun a k ↦ match a with
      | Sum.inl (i, j) => -(GxInv i * Gu i) j k
      | Sum.inr k' => if k' = k then 1 else 0 := rfl

@[simp, grind =] theorem reductionMatrix_inl {N nx nu : ℕ}
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (i : Fin N) (j : Fin nx) (k : Fin nu) :
    reductionMatrix GxInv Gu (Sum.inl (i, j)) k = -(GxInv i * Gu i) j k := rfl

@[simp, grind =] theorem reductionMatrix_inr {N nx nu : ℕ}
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (k' k : Fin nu) : reductionMatrix GxInv Gu (Sum.inr k') k = if k' = k then 1 else 0 := rfl

/-- Reduced `nu × nu` matrix `K̂_{uu} = Zᵀ K̃ Z`. -/
def reducedMatrix {N nx nu : ℕ} (Ktilde : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin nu) (Fin nu) ℝ :=
  (reductionMatrix GxInv Gu)ᵀ * Ktilde * reductionMatrix GxInv Gu

theorem reducedMatrix_def {N nx nu : ℕ}
    (Ktilde : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    reducedMatrix Ktilde GxInv Gu =
      (reductionMatrix GxInv Gu)ᵀ * Ktilde * reductionMatrix GxInv Gu := rfl

@[simp, grind =] theorem reducedMatrix_apply {N nx nu : ℕ}
    (Ktilde : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (k₁ k₂ : Fin nu) :
    reducedMatrix Ktilde GxInv Gu k₁ k₂ =
      ((reductionMatrix GxInv Gu)ᵀ * Ktilde * reductionMatrix GxInv Gu) k₁ k₂ := rfl

/-- Reduced right-hand side `-rhat_u + ∑ i, ((G_u^i)ᵀ (G_x^i)⁻ᵀ rhat_x^i +
(K̃_{u x_i} - (G_u^i)ᵀ (G_x^i)⁻ᵀ K̃_{x_i x_i}) (G_x^i)⁻¹ rhat_3^i)`. -/
def reducedRhs {N nx nu : ℕ} (Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Ktux : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (rhatX : Fin N → Fin nx → ℝ)
    (rhatU : Fin nu → ℝ) (rhat3 : Fin N → Fin nx → ℝ) : Fin nu → ℝ :=
  -rhatU + ∑ i : Fin N, (((Gu i)ᵀ * (GxInv i)ᵀ) *ᵥ rhatX i +
    (Ktux i - (Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i) *ᵥ (GxInv i *ᵥ rhat3 i))

theorem reducedRhs_def {N nx nu : ℕ} (Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Ktux : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) (rhatX : Fin N → Fin nx → ℝ)
    (rhatU : Fin nu → ℝ) (rhat3 : Fin N → Fin nx → ℝ) :
    reducedRhs Ktxx Ktux GxInv Gu rhatX rhatU rhat3 =
      -rhatU + ∑ i : Fin N, (((Gu i)ᵀ * (GxInv i)ᵀ) *ᵥ rhatX i +
        (Ktux i - (Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i) *ᵥ (GxInv i *ᵥ rhat3 i)) := rfl

@[simp, grind =] theorem reducedRhs_apply {N nx nu : ℕ}
    (Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Ktux : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (rhatX : Fin N → Fin nx → ℝ) (rhatU : Fin nu → ℝ) (rhat3 : Fin N → Fin nx → ℝ)
    (k : Fin nu) :
    reducedRhs Ktxx Ktux GxInv Gu rhatX rhatU rhat3 k =
      -rhatU k + ∑ i : Fin N, ((((Gu i)ᵀ * (GxInv i)ᵀ) *ᵥ rhatX i) k +
        ((Ktux i - (Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i) *ᵥ (GxInv i *ᵥ rhat3 i)) k) := by
  simp [reducedRhs_def]

/-- Back-substitution formula `p_x^i = -(G_x^i)⁻¹ (rhat_3^i + G_u^i p_u)`. -/
def recoverPx {nx nu : ℕ} (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Matrix (Fin nx) (Fin nu) ℝ) (rhat3 : Fin nx → ℝ) (pu : Fin nu → ℝ) : Fin nx → ℝ :=
  -(GxInv *ᵥ (rhat3 + Gu *ᵥ pu))

theorem recoverPx_def {nx nu : ℕ} (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Matrix (Fin nx) (Fin nu) ℝ) (rhat3 : Fin nx → ℝ) (pu : Fin nu → ℝ) :
    recoverPx GxInv Gu rhat3 pu = -(GxInv *ᵥ (rhat3 + Gu *ᵥ pu)) := rfl

@[simp, grind =] theorem recoverPx_apply {nx nu : ℕ} (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (Gu : Matrix (Fin nx) (Fin nu) ℝ) (rhat3 : Fin nx → ℝ) (pu : Fin nu → ℝ) (j : Fin nx) :
    recoverPx GxInv Gu rhat3 pu j = -(GxInv *ᵥ (rhat3 + Gu *ᵥ pu)) j := rfl

/-- Back-substitution formula
`p_y^i = -(G_x^i)⁻ᵀ (rhat_x^i + K̃_{x_i x_i} p_x^i + K̃_{x_i u} p_u)`. -/
def recoverPy {nx nu : ℕ} (Ktxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Ktxu : Matrix (Fin nx) (Fin nu) ℝ) (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (rhatX px : Fin nx → ℝ) (pu : Fin nu → ℝ) : Fin nx → ℝ :=
  -(GxInvᵀ *ᵥ (rhatX + Ktxx *ᵥ px + Ktxu *ᵥ pu))

theorem recoverPy_def {nx nu : ℕ} (Ktxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Ktxu : Matrix (Fin nx) (Fin nu) ℝ) (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (rhatX px : Fin nx → ℝ) (pu : Fin nu → ℝ) :
    recoverPy Ktxx Ktxu GxInv rhatX px pu =
      -(GxInvᵀ *ᵥ (rhatX + Ktxx *ᵥ px + Ktxu *ᵥ pu)) := rfl

@[simp, grind =] theorem recoverPy_apply {nx nu : ℕ} (Ktxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Ktxu : Matrix (Fin nx) (Fin nu) ℝ) (GxInv : Matrix (Fin nx) (Fin nx) ℝ)
    (rhatX px : Fin nx → ℝ) (pu : Fin nu → ℝ) (j : Fin nx) :
    recoverPy Ktxx Ktxu GxInv rhatX px pu j =
      -(GxInvᵀ *ᵥ (rhatX + Ktxx *ᵥ px + Ktxu *ᵥ pu)) j := rfl

/-- Diagonal block `A_i = [[K̃_{x_i x_i}, (G_x^i)ᵀ], [G_x^i, 0]]` of the perturbed condensed
block-angular system. -/
def condensedDiagBlock {nx : ℕ} (Ktxx Gx : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx ⊕ Fin nx) (Fin nx ⊕ Fin nx) ℝ := Matrix.fromBlocks Ktxx Gxᵀ Gx 0

theorem condensedDiagBlock_def {nx : ℕ} (Ktxx Gx : Matrix (Fin nx) (Fin nx) ℝ) :
    condensedDiagBlock Ktxx Gx = Matrix.fromBlocks Ktxx Gxᵀ Gx 0 := rfl

@[simp, grind =] theorem condensedDiagBlock_apply {nx : ℕ}
    (Ktxx Gx : Matrix (Fin nx) (Fin nx) ℝ) (a b : Fin nx ⊕ Fin nx) :
    condensedDiagBlock Ktxx Gx a b = Matrix.fromBlocks Ktxx Gxᵀ Gx 0 a b := rfl

/-- Explicit inverse block
`A_i⁻¹ = [[0, (G_x^i)⁻¹], [(G_x^i)⁻ᵀ, -(G_x^i)⁻ᵀ K̃_{x_i x_i} (G_x^i)⁻¹]]`. -/
def condensedDiagBlockInv {nx : ℕ} (Ktxx GxInv : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx ⊕ Fin nx) (Fin nx ⊕ Fin nx) ℝ :=
  Matrix.fromBlocks 0 GxInv GxInvᵀ (-GxInvᵀ * Ktxx * GxInv)

theorem condensedDiagBlockInv_def {nx : ℕ} (Ktxx GxInv : Matrix (Fin nx) (Fin nx) ℝ) :
    condensedDiagBlockInv Ktxx GxInv =
      Matrix.fromBlocks 0 GxInv GxInvᵀ (-GxInvᵀ * Ktxx * GxInv) := rfl

@[simp, grind =] theorem condensedDiagBlockInv_apply {nx : ℕ}
    (Ktxx GxInv : Matrix (Fin nx) (Fin nx) ℝ) (a b : Fin nx ⊕ Fin nx) :
    condensedDiagBlockInv Ktxx GxInv a b =
      Matrix.fromBlocks 0 GxInv GxInvᵀ (-GxInvᵀ * Ktxx * GxInv) a b := rfl

/-- Linking block `B_i = [K̃_{x_i u}; G_u^i]` of size `(Fin nx ⊕ Fin nx) × Fin nu` matching
`LinearProgramming.IsBlockAngularSol`. -/
def condensedLinkBlock {nx nu : ℕ} (Ktxu Gu : Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin nx ⊕ Fin nx) (Fin nu) ℝ := Matrix.fromRows Ktxu Gu

theorem condensedLinkBlock_def {nx nu : ℕ} (Ktxu Gu : Matrix (Fin nx) (Fin nu) ℝ) :
    condensedLinkBlock Ktxu Gu = Matrix.fromRows Ktxu Gu := rfl

@[simp, grind =] theorem condensedLinkBlock_apply {nx nu : ℕ}
    (Ktxu Gu : Matrix (Fin nx) (Fin nu) ℝ) (a : Fin nx ⊕ Fin nx) (k : Fin nu) :
    condensedLinkBlock Ktxu Gu a k = Matrix.fromRows Ktxu Gu a k := rfl

/-- Two-sided block invertibility of `condensedDiagBlock` via `condensedDiagBlockInv` whenever
each `G_x^i` is invertible (`G_x^i (G_x^i)⁻¹ = I` and `(G_x^i)⁻¹ G_x^i = I`). -/
theorem condensedDiagBlock_isBlockInvertible {N nx : ℕ}
    (Ktxx Gx GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (hGx : ∀ i, Gx i * GxInv i = 1 ∧ GxInv i * Gx i = 1) :
    LinearProgramming.IsBlockInvertible
      (fun i ↦ condensedDiagBlock (Ktxx i) (Gx i))
      (fun i ↦ condensedDiagBlockInv (Ktxx i) (GxInv i)) := by
  intro i
  have h1 : Gx i * GxInv i = 1 := (hGx i).1
  have h2 : GxInv i * Gx i = 1 := (hGx i).2
  have ht1 : (GxInv i)ᵀ * (Gx i)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have ht2 : (Gx i)ᵀ * (GxInv i)ᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  dsimp only
  constructor
  · rw [condensedDiagBlock_def, condensedDiagBlockInv_def, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, ht2, h1, Matrix.mul_assoc]
    congr 2
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht2,
      Matrix.one_mul, add_neg_cancel]
  · rw [condensedDiagBlockInv_def, condensedDiagBlock_def, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one]
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, h2, ht1]
    congr 2
    rw [Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_one, add_neg_cancel]

/-- Symmetry of `condensedDiagBlockInv Ktxx GxInv` when `Ktxx` is symmetric. -/
theorem isSymm_condensedDiagBlockInv {nx : ℕ}
    {Ktxx : Matrix (Fin nx) (Fin nx) ℝ} (hKtxx : Ktxx.IsSymm)
    (GxInv : Matrix (Fin nx) (Fin nx) ℝ) : (condensedDiagBlockInv Ktxx GxInv).IsSymm := by
  rw [Matrix.IsSymm, condensedDiagBlockInv_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_transpose]
  congr 1
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hKtxx.eq, Matrix.mul_assoc]

/-- Symmetry of `LinearProgramming.schurComplement` for the condensed block-angular system,
via `LinearProgramming.isSymm_schurComplement`. -/
theorem isSymm_schurComplement_condensedBlock {N nx nu : ℕ}
    {Ktuu : Matrix (Fin nu) (Fin nu) ℝ} (hKtuu : Ktuu.IsSymm)
    (Ktxu Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    {Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ} (hKtxx : ∀ i, (Ktxx i).IsSymm)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) :
    (LinearProgramming.schurComplement Ktuu (fun i ↦ condensedLinkBlock (Ktxu i) (Gu i))
      (fun i ↦ condensedDiagBlockInv (Ktxx i) (GxInv i))).IsSymm :=
  LinearProgramming.isSymm_schurComplement hKtuu
    fun i ↦ isSymm_condensedDiagBlockInv (hKtxx i) (GxInv i)

/-- Symmetry of `reducedMatrix Ktilde GxInv Gu` whenever `Ktilde` is symmetric. -/
theorem isSymm_reducedMatrix {N nx nu : ℕ}
    {Ktilde : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ} (hK : Ktilde.IsSymm)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    (reducedMatrix Ktilde GxInv Gu).IsSymm := by
  rw [Matrix.IsSymm, reducedMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hK.eq, Matrix.mul_assoc]

private lemma sum_transpose_fromRows_mul_fromBlocks_mul_fromRows {N nx nu : ℕ}
    (Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Ktxu Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (i : Fin N) :
    (condensedLinkBlock (Ktxu i) (Gu i))ᵀ * condensedDiagBlockInv (Ktxx i) (GxInv i) *
        condensedLinkBlock (Ktxu i) (Gu i) =
      (Gu i)ᵀ * (GxInv i)ᵀ * Ktxu i + (Ktxu i)ᵀ * GxInv i * Gu i -
        (Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i * GxInv i * Gu i := by
  have h1 : (Ktxu i)ᵀ.fromCols (Gu i)ᵀ *
      Matrix.fromBlocks 0 (GxInv i) (GxInv i)ᵀ (-(GxInv i)ᵀ * Ktxx i * GxInv i) =
      Matrix.fromCols ((Gu i)ᵀ * (GxInv i)ᵀ)
        ((Ktxu i)ᵀ * GxInv i - (Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i * GxInv i) := by
    ext k₁ (x | x)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
      rw [Matrix.sub_apply, Matrix.mul_apply,
        show ((Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i * GxInv i) k₁ x =
            ∑ x₁ : Fin nx, (Gu i)ᵀ k₁ x₁ * ((GxInv i)ᵀ * Ktxx i * GxInv i) x₁ x by
          rw [Matrix.mul_assoc (Gu i)ᵀ, Matrix.mul_assoc (Gu i)ᵀ, Matrix.mul_apply]]
      simp only [Matrix.neg_mul, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [condensedLinkBlock_def, condensedDiagBlockInv_def, Matrix.transpose_fromRows, h1]
  ext k₁ k₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  have ha : ∑ x : Fin nx, ((Gu i)ᵀ * (GxInv i)ᵀ) k₁ x * Ktxu i x k₂ =
      ((Gu i)ᵀ * (GxInv i)ᵀ * Ktxu i) k₁ k₂ := rfl
  have hb : ∑ x : Fin nx,
      ((Ktxu i)ᵀ * GxInv i - (Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i * GxInv i) k₁ x * Gu i x k₂ =
      (((Ktxu i)ᵀ * GxInv i - (Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i * GxInv i) * Gu i) k₁ k₂ := rfl
  rw [ha, hb, Matrix.sub_mul]; simp only [Matrix.sub_apply, Matrix.add_apply]; ring

/-- Schur-complement identity matching the block-angular Schur complement to `Zᵀ K̃ Z`:
`LinearProgramming.schurComplement Ktuu B MInv = reducedMatrix K̃ GxInv Gu`. -/
theorem schurComplement_condensedBlock_eq_reducedMatrix {N nx nu : ℕ}
    (Ktilde : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Ktxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ktuu : Matrix (Fin nu) (Fin nu) ℝ)
    (hK_xx : ∀ i₁ i₂ j₁ j₂,
      Ktilde (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) = if i₁ = i₂ then Ktxx i₁ j₁ j₂ else 0)
    (hK_xu : ∀ i j k, Ktilde (Sum.inl (i, j)) (Sum.inr k) = Ktxu i j k)
    (hK_ux : ∀ k i j, Ktilde (Sum.inr k) (Sum.inl (i, j)) = Ktxu i j k)
    (hK_uu : ∀ k₁ k₂, Ktilde (Sum.inr k₁) (Sum.inr k₂) = Ktuu k₁ k₂)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    LinearProgramming.schurComplement Ktuu (fun i ↦ condensedLinkBlock (Ktxu i) (Gu i))
        (fun i ↦ condensedDiagBlockInv (Ktxx i) (GxInv i)) =
      reducedMatrix Ktilde GxInv Gu := by
  ext k₁ k₂
  rw [LinearProgramming.schurComplement_apply]
  simp_rw [sum_transpose_fromRows_mul_fromBlocks_mul_fromRows]
  rw [reducedMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.add_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Matrix.transpose_apply, reductionMatrix_inl, reductionMatrix_inr]
  have hKZ_inl : ∀ i j, (Ktilde * reductionMatrix GxInv Gu) (Sum.inl (i, j)) k₂ =
      Ktxu i j k₂ - (Ktxx i * GxInv i * Gu i) j k₂ := fun i j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [hK_xx, hK_xu, reductionMatrix_inl, reductionMatrix_inr]
    have hs1 : (∑ i' : Fin N, ∑ j' : Fin nx,
        (if i = i' then Ktxx i j j' else 0) * -(GxInv i' * Gu i') j' k₂) =
        -(Ktxx i * GxInv i * Gu i) j k₂ := by
      rw [Finset.sum_eq_single i] <;>
        [ (simp only [↓reduceIte, mul_neg, Finset.sum_neg_distrib, Matrix.mul_assoc]; rfl);
          (intro i' _ hi'; simp [hi'.symm]); (intro hi; exact (hi (Finset.mem_univ i)).elim) ]
    have hs2 : (∑ k' : Fin nu, Ktxu i j k' * (if k' = k₂ then 1 else 0)) = Ktxu i j k₂ := by simp
    rw [hs1, hs2]; ring
  have hKZ_inr : ∀ k', (Ktilde * reductionMatrix GxInv Gu) (Sum.inr k') k₂ =
      Ktuu k' k₂ - ∑ i : Fin N, ((Ktxu i)ᵀ * GxInv i * Gu i) k' k₂ := fun k' ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [hK_ux, hK_uu, reductionMatrix_inl, reductionMatrix_inr]
    have hs1 : (∑ i : Fin N, ∑ j : Fin nx, Ktxu i j k' * -(GxInv i * Gu i) j k₂) =
        -∑ i : Fin N, ((Ktxu i)ᵀ * GxInv i * Gu i) k' k₂ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_neg, Finset.sum_neg_distrib, Matrix.mul_assoc]; rfl
    have hs2 : (∑ k'' : Fin nu, Ktuu k' k'' * (if k'' = k₂ then 1 else 0)) = Ktuu k' k₂ := by simp
    rw [hs1, hs2]; ring
  simp_rw [hKZ_inl, hKZ_inr]
  have hs_inl : (∑ i : Fin N, ∑ j : Fin nx,
      -(GxInv i * Gu i) j k₁ * (Ktxu i j k₂ - (Ktxx i * GxInv i * Gu i) j k₂)) =
      ∑ i : Fin N, (((Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i * GxInv i * Gu i) k₁ k₂ -
        ((Gu i)ᵀ * (GxInv i)ᵀ * Ktxu i) k₁ k₂) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm1 : (∑ j : Fin nx, (GxInv i * Gu i) j k₁ * Ktxu i j k₂) =
        ((Gu i)ᵀ * (GxInv i)ᵀ * Ktxu i) k₁ k₂ :=
      show ((GxInv i * Gu i)ᵀ * Ktxu i) k₁ k₂ = _ from
        congr_fun (congr_fun (by rw [Matrix.transpose_mul]) k₁) k₂
    have hm2 : (∑ j : Fin nx, (GxInv i * Gu i) j k₁ * (Ktxx i * GxInv i * Gu i) j k₂) =
        ((Gu i)ᵀ * (GxInv i)ᵀ * Ktxx i * GxInv i * Gu i) k₁ k₂ :=
      show ((GxInv i * Gu i)ᵀ * (Ktxx i * GxInv i * Gu i)) k₁ k₂ = _ from
        congr_fun (congr_fun (by simp only [Matrix.transpose_mul, Matrix.mul_assoc]; rfl) k₁) k₂
    rw [← hm1, ← hm2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hs_inr : (∑ k' : Fin nu, (if k' = k₁ then (1 : ℝ) else 0) *
        (Ktuu k' k₂ - ∑ i : Fin N, ((Ktxu i)ᵀ * GxInv i * Gu i) k' k₂)) =
      Ktuu k₁ k₂ - ∑ i : Fin N, ((Ktxu i)ᵀ * GxInv i * Gu i) k₁ k₂ := by simp
  rw [hs_inl, hs_inr]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Exact equivalence between the condensed KKT system (with `K + Σ_p`) and
`LinearProgramming.IsBlockAngularSol` for `condensedDiagBlock` and `condensedLinkBlock`. -/
theorem isCondensedKKTSol_iff_blockAngularSol {N nx nu : ℕ}
    (K : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (Kxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Kxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ)
    (hK_xx : ∀ i₁ i₂ j₁ j₂,
      K (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) = if i₁ = i₂ then Kxx i₁ j₁ j₂ else 0)
    (hK_xu : ∀ i j k, K (Sum.inl (i, j)) (Sum.inr k) = Kxu i j k)
    (hK_ux : ∀ k i j, K (Sum.inr k) (Sum.inl (i, j)) = Kxu i j k)
    (hK_uu : ∀ k₁ k₂, K (Sum.inr k₁) (Sum.inr k₂) = Kuu k₁ k₂)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ)
    (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (Gx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (hG_x : ∀ i₁ j₁ i₂ j₂,
      G (i₁, j₁) (Sum.inl (i₂, j₂)) = if i₂ = i₁ then Gx i₁ j₁ j₂ else 0)
    (hG_u : ∀ i j k, G (i, j) (Sum.inr k) = Gu i j k)
    (rhatX : Fin N → Fin nx → ℝ) (rhatU : Fin nu → ℝ) (rhat3 : Fin N → Fin nx → ℝ)
    (px : Fin N → Fin nx → ℝ) (pu : Fin nu → ℝ) (py : Fin N → Fin nx → ℝ) :
    IsCondensedKKTSol K (Sum.elim (Function.uncurry sigX) sigU) G
        (Sum.elim (Function.uncurry rhatX) rhatU) (Function.uncurry rhat3)
        (packXU px pu) (Function.uncurry py) ↔
      LinearProgramming.IsBlockAngularSol
        (fun i ↦ condensedDiagBlock (Kxx i + Matrix.diagonal (sigX i)) (Gx i))
        (fun i ↦ condensedLinkBlock (Kxu i) (Gu i)) (Kuu + Matrix.diagonal sigU)
        (fun i ↦ -Sum.elim (rhatX i) (rhat3 i)) (-rhatU)
        (fun i ↦ Sum.elim (px i) (py i)) pu := by
  have hKtilde := blockMatrix_add_diag K Kxx Kxu (fun i ↦ (Kxu i)ᵀ) Kuu
    hK_xx hK_xu hK_ux hK_uu sigX sigU
  have hc1_x : ∀ i j,
      ((K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU)) *ᵥ packXU px pu +
        Gᵀ *ᵥ Function.uncurry py) (Sum.inl (i, j)) =
      ((Kxx i + Matrix.diagonal (sigX i)) *ᵥ px i + (Gx i)ᵀ *ᵥ py i + Kxu i *ᵥ pu) j := by
    intro i j
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.transpose_apply, hKtilde.1, hKtilde.2.1, hG_x,
      packXU_inl, packXU_inr, Function.uncurry_apply_pair]
    have hs1 : (∑ i₂ : Fin N, ∑ j₂ : Fin nx,
        (if i = i₂ then (Kxx i + Matrix.diagonal (sigX i)) j j₂ else 0) * px i₂ j₂) =
        ∑ j₂ : Fin nx, (Kxx i + Matrix.diagonal (sigX i)) j j₂ * px i j₂ := by
      rw [Finset.sum_eq_single i] <;> [simp; (intro i' _ hi'; simp [hi'.symm]);
        (intro hi; exact (hi (Finset.mem_univ i)).elim)]
    have hs2 : (∑ i₁ : Fin N, ∑ j₁ : Fin nx,
        (if i = i₁ then Gx i₁ j₁ j else 0) * py i₁ j₁) =
        ∑ j₁ : Fin nx, Gx i j₁ j * py i j₁ := by
      rw [Finset.sum_eq_single i] <;> [simp; (intro i' _ hi'; simp [hi'.symm]);
        (intro hi; exact (hi (Finset.mem_univ i)).elim)]
    rw [hs1, hs2]; ring
  have hc1_u : ∀ k,
      ((K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU)) *ᵥ packXU px pu +
        Gᵀ *ᵥ Function.uncurry py) (Sum.inr k) =
      ((∑ i : Fin N, ((Kxu i)ᵀ *ᵥ px i + (Gu i)ᵀ *ᵥ py i)) +
        (Kuu + Matrix.diagonal sigU) *ᵥ pu) k := by
    intro k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.transpose_apply, hKtilde.2.2.1, hKtilde.2.2.2, hG_u,
      packXU_inl, packXU_inr, Function.uncurry_apply_pair, Finset.sum_apply,
      Finset.sum_add_distrib]
    ring
  have hc2 : ∀ i j, (G *ᵥ packXU px pu) (i, j) = (Gx i *ᵥ px i + Gu i *ᵥ pu) j := by
    intro i j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      hG_x, hG_u, packXU_inl, packXU_inr, Pi.add_apply]
    congr 1; rw [Finset.sum_eq_single i] <;> [simp; (intro i' _ hi'; simp [hi']);
      (intro hi; exact (hi (Finset.mem_univ i)).elim)]
  have hba_block : ∀ i : Fin N,
      (condensedDiagBlock (Kxx i + Matrix.diagonal (sigX i)) (Gx i) *ᵥ Sum.elim (px i) (py i) +
          condensedLinkBlock (Kxu i) (Gu i) *ᵥ pu = -Sum.elim (rhatX i) (rhat3 i)) ↔
      ((Kxx i + Matrix.diagonal (sigX i)) *ᵥ px i + (Gx i)ᵀ *ᵥ py i + Kxu i *ᵥ pu = -rhatX i ∧
        Gx i *ᵥ px i + Gu i *ᵥ pu = -rhat3 i) := by
    intro i
    have hlhs :
        condensedDiagBlock (Kxx i + Matrix.diagonal (sigX i)) (Gx i) *ᵥ Sum.elim (px i) (py i) +
          condensedLinkBlock (Kxu i) (Gu i) *ᵥ pu =
        Sum.elim
          ((Kxx i + Matrix.diagonal (sigX i)) *ᵥ px i + (Gx i)ᵀ *ᵥ py i + Kxu i *ᵥ pu)
          (Gx i *ᵥ px i + Gu i *ᵥ pu) := by
      ext (j | j) <;> simp [condensedDiagBlock_def, condensedLinkBlock_def,
        Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, add_assoc]
    rw [hlhs]
    constructor
    · intro h; exact ⟨funext fun j ↦ congr_fun h (.inl j), funext fun j ↦ congr_fun h (.inr j)⟩
    · rintro ⟨h1, h2⟩; ext (j | j) <;> [exact congr_fun h1 j; exact congr_fun h2 j]
  have hba_link :
      ((∑ i : Fin N, (condensedLinkBlock (Kxu i) (Gu i))ᵀ *ᵥ Sum.elim (px i) (py i)) +
          (Kuu + Matrix.diagonal sigU) *ᵥ pu = -rhatU) ↔
      ((∑ i : Fin N, ((Kxu i)ᵀ *ᵥ px i + (Gu i)ᵀ *ᵥ py i)) +
          (Kuu + Matrix.diagonal sigU) *ᵥ pu = -rhatU) := by
    have hterm : ∀ i : Fin N,
        (condensedLinkBlock (Ktxu := Kxu i) (Gu := Gu i))ᵀ *ᵥ Sum.elim (px i) (py i) =
          (Kxu i)ᵀ *ᵥ px i + (Gu i)ᵀ *ᵥ py i := fun i ↦ by
      rw [condensedLinkBlock_def, Matrix.transpose_fromRows, Matrix.fromCols_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp_rw [hterm]
  rw [isCondensedKKTSol_iff, LinearProgramming.isBlockAngularSol_iff, hba_link]
  simp_rw [hba_block]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · ext j; simpa [hc1_x i j] using congr_fun h1 (Sum.inl (i, j))
    · ext j; simpa [hc2 i j] using congr_fun h2 (i, j)
    · ext k; simpa [hc1_u k] using congr_fun h1 (Sum.inr k)
  · rintro ⟨hi, hu⟩
    refine ⟨?_, ?_⟩
    · ext (⟨i, j⟩ | k)
      · simpa [hc1_x i j] using congr_fun (hi i).1 j
      · simpa [hc1_u k] using congr_fun hu k
    · ext ⟨i, j⟩; simpa [hc2 i j] using congr_fun (hi i).2 j

private lemma schurRhs_condensedBlock_eq_reducedRhs {N nx nu : ℕ}
    (Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Ktxu Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (rhatX : Fin N → Fin nx → ℝ) (rhatU : Fin nu → ℝ) (rhat3 : Fin N → Fin nx → ℝ) :
    LinearProgramming.schurRhs (fun i ↦ condensedLinkBlock (Ktxu i) (Gu i))
        (fun i ↦ condensedDiagBlockInv (Ktxx i) (GxInv i))
        (fun i ↦ -Sum.elim (rhatX i) (rhat3 i)) (-rhatU) =
      reducedRhs Ktxx (fun i ↦ (Ktxu i)ᵀ) GxInv Gu rhatX rhatU rhat3 := by
  rw [LinearProgramming.schurRhs_def, reducedRhs_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condensedLinkBlock_def, condensedDiagBlockInv_def, Matrix.transpose_fromRows,
    Matrix.mulVec_neg, Matrix.mulVec_neg, neg_neg, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add, Matrix.fromCols_mulVec, Matrix.sub_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_add, Matrix.mulVec_neg,
    Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma blockBackSub_condensedBlock_eq {N nx nu : ℕ}
    (Ktxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Ktxu Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (rhatX rhat3 px : Fin N → Fin nx → ℝ) (pu : Fin nu → ℝ) (py : Fin N → Fin nx → ℝ) :
    (fun i ↦ Sum.elim (px i) (py i)) =
        LinearProgramming.blockBackSub (fun i ↦ condensedLinkBlock (Ktxu i) (Gu i))
          (fun i ↦ condensedDiagBlockInv (Ktxx i) (GxInv i))
          (fun i ↦ -Sum.elim (rhatX i) (rhat3 i)) pu ↔
      (∀ i, px i = recoverPx (GxInv i) (Gu i) (rhat3 i) pu) ∧
      (∀ i, py i = recoverPy (Ktxx i) (Ktxu i) (GxInv i) (rhatX i) (px i) pu) := by
  have hsub : ∀ i : Fin N,
      LinearProgramming.blockBackSub (fun i ↦ condensedLinkBlock (Ktxu i) (Gu i))
          (fun i ↦ condensedDiagBlockInv (Ktxx i) (GxInv i))
          (fun i ↦ -Sum.elim (rhatX i) (rhat3 i)) pu i =
        Sum.elim (recoverPx (GxInv i) (Gu i) (rhat3 i) pu)
          (recoverPy (Ktxx i) (Ktxu i) (GxInv i) (rhatX i)
            (recoverPx (GxInv i) (Gu i) (rhat3 i) pu) pu) := by
    intro i
    rw [LinearProgramming.blockBackSub_def, condensedLinkBlock_def, condensedDiagBlockInv_def]
    have hdiff : -Sum.elim (rhatX i) (rhat3 i) - Matrix.fromRows (Ktxu i) (Gu i) *ᵥ pu =
        -Sum.elim (rhatX i + Ktxu i *ᵥ pu) (rhat3 i + Gu i *ᵥ pu) := by
      ext (j | j) <;> simp [Matrix.fromRows_mulVec] <;> ring
    rw [hdiff, Matrix.mulVec_neg, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]
    simp_rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (j | j)
    · simp [recoverPx_def]
    · simp only [Pi.neg_apply, Pi.add_apply, Sum.elim_inr, recoverPy_def, recoverPx_def,
        Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
        Matrix.neg_mul, Matrix.mul_assoc]
      abel
  constructor
  · intro h
    have h1 : ∀ i, px i = recoverPx (GxInv i) (Gu i) (rhat3 i) pu := fun i ↦ by
      have hi := congr_fun h i; rw [hsub i] at hi; exact funext fun j ↦ congr_fun hi (.inl j)
    refine ⟨h1, fun i ↦ ?_⟩
    have hi := congr_fun h i; rw [hsub i, ← h1 i] at hi
    exact funext fun j ↦ congr_fun hi (.inr j)
  · rintro ⟨h1, h2⟩
    funext i; rw [hsub i, ← h1 i]
    ext (j | j)
    · rfl
    · exact congr_fun (h2 i) j

/-- **Repaired reduction equivalence**: under block-angular structure on `K`
(`K_{u x_i} = K_{x_i u}ᵀ`) and `G` together with invertible `G_x^i`, the condensed KKT system
with `K + Σ_p` holds if and only if `p_u` solves the `n_u × n_u` reduced system
`(Zᵀ (K + Σ_p) Z) *ᵥ p_u = reducedRhs` and `p_x^i, p_y^i` satisfy `recoverPx`, `recoverPy`. -/
theorem isCondensedKKTSol_iff_reduced {N nx nu : ℕ}
    (K : Matrix (BlockFullVar N nx nu) (BlockFullVar N nx nu) ℝ)
    (Kxx : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Kxu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Kuu : Matrix (Fin nu) (Fin nu) ℝ)
    (hK_xx : ∀ i₁ i₂ j₁ j₂,
      K (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂)) = if i₁ = i₂ then Kxx i₁ j₁ j₂ else 0)
    (hK_xu : ∀ i j k, K (Sum.inl (i, j)) (Sum.inr k) = Kxu i j k)
    (hK_ux : ∀ k i j, K (Sum.inr k) (Sum.inl (i, j)) = Kxu i j k)
    (hK_uu : ∀ k₁ k₂, K (Sum.inr k₁) (Sum.inr k₂) = Kuu k₁ k₂)
    (sigX : Fin N → Fin nx → ℝ) (sigU : Fin nu → ℝ)
    (G : Matrix (Fin N × Fin nx) (BlockFullVar N nx nu) ℝ)
    (Gx GxInv : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Gu : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (hG_x : ∀ i₁ j₁ i₂ j₂,
      G (i₁, j₁) (Sum.inl (i₂, j₂)) = if i₂ = i₁ then Gx i₁ j₁ j₂ else 0)
    (hG_u : ∀ i j k, G (i, j) (Sum.inr k) = Gu i j k)
    (hGxInv : ∀ i, Gx i * GxInv i = 1 ∧ GxInv i * Gx i = 1)
    (rhatX : Fin N → Fin nx → ℝ) (rhatU : Fin nu → ℝ) (rhat3 : Fin N → Fin nx → ℝ)
    (px : Fin N → Fin nx → ℝ) (pu : Fin nu → ℝ) (py : Fin N → Fin nx → ℝ) :
    IsCondensedKKTSol K (Sum.elim (Function.uncurry sigX) sigU) G
        (Sum.elim (Function.uncurry rhatX) rhatU) (Function.uncurry rhat3)
        (packXU px pu) (Function.uncurry py) ↔
      reducedMatrix (K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
          GxInv Gu *ᵥ pu =
        reducedRhs (fun i ↦ Kxx i + Matrix.diagonal (sigX i)) (fun i ↦ (Kxu i)ᵀ)
          GxInv Gu rhatX rhatU rhat3 ∧
      (∀ i, px i = recoverPx (GxInv i) (Gu i) (rhat3 i) pu) ∧
      (∀ i, py i = recoverPy (Kxx i + Matrix.diagonal (sigX i)) (Kxu i) (GxInv i)
        (rhatX i) (px i) pu) := by
  have hba := isCondensedKKTSol_iff_blockAngularSol K Kxx Kxu Kuu hK_xx hK_xu hK_ux hK_uu
    sigX sigU G Gx Gu hG_x hG_u rhatX rhatU rhat3 px pu py
  have hinv := condensedDiagBlock_isBlockInvertible
    (fun i ↦ Kxx i + Matrix.diagonal (sigX i)) Gx GxInv hGxInv
  have hschur := LinearProgramming.schurComplement_system_iff
    (M₀ := Kuu + Matrix.diagonal sigU) (B := fun i ↦ condensedLinkBlock (Kxu i) (Gu i))
    (r := fun i ↦ -Sum.elim (rhatX i) (rhat3 i)) (r₀ := -rhatU)
    (y := fun i ↦ Sum.elim (px i) (py i)) (y₀ := pu) hinv
  have hKt := blockMatrix_add_diag K Kxx Kxu (fun i ↦ (Kxu i)ᵀ) Kuu
    hK_xx hK_xu hK_ux hK_uu sigX sigU
  have hsc_eq := schurComplement_condensedBlock_eq_reducedMatrix
    (K + Matrix.diagonal (Sum.elim (Function.uncurry sigX) sigU))
    (fun i ↦ Kxx i + Matrix.diagonal (sigX i)) Kxu (Kuu + Matrix.diagonal sigU)
    hKt.1 hKt.2.1 hKt.2.2.1 hKt.2.2.2 GxInv Gu
  have hrhs_eq := schurRhs_condensedBlock_eq_reducedRhs
    (fun i ↦ Kxx i + Matrix.diagonal (sigX i)) Kxu Gu GxInv rhatX rhatU rhat3
  have hback := blockBackSub_condensedBlock_eq
    (fun i ↦ Kxx i + Matrix.diagonal (sigX i)) Kxu Gu GxInv rhatX rhat3 px pu py
  rw [hba, hschur, hsc_eq, hrhs_eq, hback]

/-- **Counterexample to the `Σ_p`-omitted reduction equations**:
even for a concrete `C^∞` `BlockNLP 1 1 1 1` instance with strictly positive barrier scalings
`Σ_x = 1, Σ_u = 1, Σ_s = 1`, invertible `G_x = 1`, and a valid solution to `IsCondensedKKTSol`,
the unperturbed `Σ_p`-omitted reduced equation `Zᵀ K Z *ᵥ p_u = ...` fails whenever
`Σ_u *ᵥ p_u ≠ 0` (`p_u = 1`). -/
theorem exists_counterexample_paperCondensedUnperturbed_ne_condensed :
    ∃ (P : BlockNLP 1 1 1 1)
      (x : Fin 1 → Fin 1 → ℝ) (u : Fin 1 → ℝ) (y : Fin 1 → Fin 1 → ℝ) (z : Fin 1 → Fin 1 → ℝ)
      (sigX : Fin 1 → Fin 1 → ℝ) (sigU : Fin 1 → ℝ) (sigS : Fin 1 → Fin 1 → ℝ)
      (rx : Fin 1 → Fin 1 → ℝ) (ru : Fin 1 → ℝ) (r2 r3 r4 : Fin 1 → Fin 1 → ℝ)
      (px : Fin 1 → Fin 1 → ℝ) (pu : Fin 1 → ℝ) (py : Fin 1 → Fin 1 → ℝ),
      (∀ i j, 0 < sigX i j) ∧ (∀ k, 0 < sigU k) ∧ (∀ i r, 0 < sigS i r) ∧
      IsUnit (P.blockEqJacX 0 (x 0) u) ∧
      IsCondensedKKTSol
        (condensedMatrix (P.lagrangianHessian x u y z) (P.ineqJacobian x u)
          (Function.uncurry sigS))
        (Sum.elim (Function.uncurry sigX) sigU) (P.eqJacobian x u)
        (condensedRhs (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
          (Function.uncurry r4) (P.ineqJacobian x u) (Function.uncurry sigS))
        (Function.uncurry r3) (packXU px pu) (Function.uncurry py) ∧
      ¬ (reducedMatrix
            (condensedMatrix (P.lagrangianHessian x u y z) (P.ineqJacobian x u)
              (Function.uncurry sigS))
            (fun i ↦ (P.blockEqJacX i (x i) u)⁻¹) (fun i ↦ P.blockEqJacU i (x i) u) *ᵥ pu =
          reducedRhs
            (fun i ↦ condensedXX (P.blockHessXX i (x i) u (y i) (z i))
              (P.blockIneqJacX i (x i) u) (sigS i))
            (fun i ↦ condensedUX (P.blockHessUX i (x i) u (y i) (z i))
              (P.blockIneqJacU i (x i) u) (P.blockIneqJacX i (x i) u) (sigS i))
            (fun i ↦ (P.blockEqJacX i (x i) u)⁻¹) (fun i ↦ P.blockEqJacU i (x i) u)
            (unpackX (condensedRhs (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
              (Function.uncurry r4) (P.ineqJacobian x u) (Function.uncurry sigS)))
            (unpackU (condensedRhs (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
              (Function.uncurry r4) (P.ineqJacobian x u) (Function.uncurry sigS))) r3) := by
  let px0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  let pu0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  let P : BlockNLP 1 1 1 1 :=
    { obj := fun _ xu ↦ ((xu.1 0) ^ 2 + (xu.2 0) ^ 2) / 2
      eqCon := fun _ xu j ↦ xu.1 j
      ineqCon := fun _ xu _ ↦ xu.1 0 - 1
      contDiff_obj := fun _ ↦ ((px0.contDiff.pow 2).add (pu0.contDiff.pow 2)).div_const 2
      contDiff_eqCon := fun _ ↦ (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).contDiff
      contDiff_ineqCon := fun _ ↦ contDiff_pi.mpr fun _ ↦ px0.contDiff.sub contDiff_const }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1; let u : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → Fin 1 → ℝ := 0; let z : Fin 1 → Fin 1 → ℝ := 0
  let sigX : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1; let sigU : Fin 1 → ℝ := fun _ ↦ 1
  let sigS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let px : Fin 1 → Fin 1 → ℝ := 0; let pu : Fin 1 → ℝ := fun _ ↦ 1
  let py : Fin 1 → Fin 1 → ℝ := 0; let rx : Fin 1 → Fin 1 → ℝ := 0
  let ru : Fin 1 → ℝ := fun _ ↦ -2; let r2 : Fin 1 → Fin 1 → ℝ := 0
  let r3 : Fin 1 → Fin 1 → ℝ := 0; let r4 : Fin 1 → Fin 1 → ℝ := 0
  have hfst : HasFDerivAt (P.eqCon 0)
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) (x 0, u) :=
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).hasFDerivAt
  have hGx : P.blockEqJacX 0 (x 0) u = 1 := by
    ext j₁ j₂; obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
    simp [BlockNLP.blockEqJacX_apply, P, hfst.fderiv]
  have hGu : P.blockEqJacU 0 (x 0) u = 0 := by
    ext j' k'; simp [BlockNLP.blockEqJacU_apply, P, hfst.fderiv]
  have hHu : P.blockIneqJacU 0 (x 0) u = 0 := by
    ext r' k'
    have hf : HasFDerivAt (P.ineqCon 0) (ContinuousLinearMap.pi fun _ : Fin 1 ↦ px0) (x 0, u) :=
      hasFDerivAt_pi.mpr fun _ ↦ px0.hasFDerivAt.sub_const 1
    simp [BlockNLP.blockIneqJacU_apply, hf.fderiv, px0]
  have hLfd : ∀ xu : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      HasFDerivAt (P.blockLag 0 (y 0) (z 0)) ((xu.1 0) • px0 + (xu.2 0) • pu0) xu := fun xu ↦ by
    have hpx2 : HasFDerivAt (fun q ↦ (px0 q) ^ 2) ((2 * xu.1 0) • px0) xu :=
      (px0.hasFDerivAt.pow 2).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [px0])
    have hpu2 : HasFDerivAt (fun q ↦ (pu0 q) ^ 2) ((2 * xu.2 0) • pu0) xu :=
      (pu0.hasFDerivAt.pow 2).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [pu0])
    have hL_eq : P.blockLag 0 (y 0) (z 0) = fun q ↦ ((px0 q) ^ 2 + (pu0 q) ^ 2) * (2 : ℝ)⁻¹ := by
      ext q; simp [BlockNLP.blockLag_def, P, y, z, px0, pu0, div_eq_mul_inv]
    rw [hL_eq]
    refine ((hpx2.add hpu2).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [px0, pu0]; ring
  have hL2 : fderiv ℝ (fderiv ℝ (P.blockLag 0 (y 0) (z 0))) (x 0, u) =
      px0.smulRight px0 + pu0.smulRight pu0 := by
    rw [show fderiv ℝ (P.blockLag 0 (y 0) (z 0)) =
        fun xu ↦ (xu.1 0) • px0 + (xu.2 0) • pu0 from funext fun xu ↦ (hLfd xu).fderiv]
    exact ((px0.hasFDerivAt.smul_const px0).add (pu0.hasFDerivAt.smul_const pu0)).fderiv
  have hW_uu : P.blockHessUUi 0 (x 0) u (y 0) (z 0) = 1 := by
    ext k₁ k₂; obtain rfl := Fin.eq_zero k₁; obtain rfl := Fin.eq_zero k₂
    simp [BlockNLP.blockHessUUi_apply, hL2, px0, pu0]
  have hW_xu : P.blockHessXU 0 (x 0) u (y 0) (z 0) = 0 := by
    ext j k; obtain rfl := Fin.eq_zero j; obtain rfl := Fin.eq_zero k
    simp [BlockNLP.blockHessXU_apply, hL2, px0, pu0]
  have hK_block := condensedMatrix_block (P.lagrangianHessian x u y z)
    (fun i ↦ P.blockHessXX i (x i) u (y i) (z i))
    (fun i ↦ P.blockHessXU i (x i) u (y i) (z i))
    (fun i ↦ P.blockHessUX i (x i) u (y i) (z i))
    (∑ i : Fin 1, P.blockHessUUi i (x i) u (y i) (z i))
    (P.lagrangianHessian_block x u y z).1 (P.lagrangianHessian_block x u y z).2.1
    (P.lagrangianHessian_block x u y z).2.2.1 (P.lagrangianHessian_block x u y z).2.2.2
    (P.ineqJacobian x u) (fun i ↦ P.blockIneqJacX i (x i) u) (fun i ↦ P.blockIneqJacU i (x i) u)
    (fun i₁ r i₂ j ↦ (P.ineqJacobian_block x u i₁ r).1 i₂ j)
    (fun i r k ↦ (P.ineqJacobian_block x u i r).2 k) sigS
  have hK_uu : condensedMatrix (P.lagrangianHessian x u y z) (P.ineqJacobian x u)
      (Function.uncurry sigS) (Sum.inr 0) (Sum.inr 0) = 1 := by
    rw [hK_block.2.2.2, condensedUU_apply, Fin.sum_univ_one, Fin.sum_univ_one, hW_uu,
      condensedUUi_apply, hHu]; simp
  have hK_xu : condensedMatrix (P.lagrangianHessian x u y z) (P.ineqJacobian x u)
      (Function.uncurry sigS) (Sum.inl (0, 0)) (Sum.inr 0) = 0 := by
    rw [hK_block.2.1, condensedXU_apply, hW_xu, hHu]; simp
  have hrhs_eq :
      condensedRhs (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
        (Function.uncurry r4) (P.ineqJacobian x u) (Function.uncurry sigS) =
      Sum.elim (Function.uncurry rx) ru := by
    rw [condensedRhs_def, show Function.uncurry r2 = 0 from funext fun ⟨_, _⟩ ↦ rfl,
      Matrix.mulVec_zero, sub_zero, Matrix.mulVec_zero, add_zero]
  have hcond :
      IsCondensedKKTSol
        (condensedMatrix (P.lagrangianHessian x u y z) (P.ineqJacobian x u)
          (Function.uncurry sigS))
        (Sum.elim (Function.uncurry sigX) sigU) (P.eqJacobian x u)
        (condensedRhs (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
          (Function.uncurry r4) (P.ineqJacobian x u) (Function.uncurry sigS))
        (Function.uncurry r3) (packXU px pu) (Function.uncurry py) := by
    rw [hrhs_eq, isCondensedKKTSol_iff]
    refine ⟨?_, ?_⟩
    · ext (⟨i, j⟩ | k)
      · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
        simp [-condensedMatrix_apply, px, pu, py, rx, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.add_apply, hK_xu,
          Matrix.diagonal_apply]
      · obtain rfl := Fin.eq_zero k
        simp [-condensedMatrix_apply, px, pu, py, ru, sigU, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.add_apply, hK_uu,
          Matrix.diagonal_apply]; norm_num
    · ext ⟨i, j⟩; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      have hGb := P.eqJacobian_block x u 0 0
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hGb.1 0 0, hGb.2 0, hGu]
      simp [px, pu, r3]
  refine ⟨P, x, u, y, z, sigX, sigU, sigS, rx, ru, r2, r3, r4, px, pu, py,
    fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, ?_, hcond, ?_⟩
  · rw [hGx]; exact isUnit_one
  · intro hwrong
    have h0 := congr_fun hwrong 0
    have hGu_all : ∀ i : Fin 1, P.blockEqJacU i (x i) u = 0 := fun i ↦ by
      obtain rfl := Fin.eq_zero i; exact hGu
    have hLHS :
        (reducedMatrix (condensedMatrix (P.lagrangianHessian x u y z) (P.ineqJacobian x u)
          (Function.uncurry sigS)) (fun i ↦ (P.blockEqJacX i (x i) u)⁻¹)
          (fun i ↦ P.blockEqJacU i (x i) u) *ᵥ pu) 0 = 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, reducedMatrix_apply,
        Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.transpose_apply,
        reductionMatrix_inl, reductionMatrix_inr, hGu_all, Matrix.zero_apply, ↓reduceIte,
        mul_one, one_mul, hK_uu, pu]
      norm_num
    have hRHS :
        reducedRhs
          (fun i ↦ condensedXX (P.blockHessXX i (x i) u (y i) (z i))
            (P.blockIneqJacX i (x i) u) (sigS i))
          (fun i ↦ condensedUX (P.blockHessUX i (x i) u (y i) (z i))
            (P.blockIneqJacU i (x i) u) (P.blockIneqJacX i (x i) u) (sigS i))
          (fun i ↦ (P.blockEqJacX i (x i) u)⁻¹) (fun i ↦ P.blockEqJacU i (x i) u)
          (unpackX (condensedRhs (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
            (Function.uncurry r4) (P.ineqJacobian x u) (Function.uncurry sigS)))
          (unpackU (condensedRhs (Sum.elim (Function.uncurry rx) ru) (Function.uncurry r2)
            (Function.uncurry r4) (P.ineqJacobian x u) (Function.uncurry sigS))) r3 0 = 2 := by
      rw [hrhs_eq]; have hr30 : r3 0 = 0 := rfl
      simp [reducedRhs_apply, hr30, hGu_all, rx, ru]
    rw [hLHS, hRHS] at h0; norm_num at h0

end Reduction

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private lemma fderiv_slackEq_eval {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (s : Fin N → Fin m → ℝ) :
    (∀ i j₁ i' j₂, fderiv ℝ (P.slackedProgram.eqCon (Sum.inl (i, j₁)))
      (WithLp.toLp 2 (packXUS x u s)) (EuclideanSpace.single (Sum.inl (i', j₂)) (1 : ℝ)) =
        if i' = i then P.blockEqJacX i (x i) u j₁ j₂ else 0) ∧
    (∀ i j₁ i' r', fderiv ℝ (P.slackedProgram.eqCon (Sum.inl (i, j₁)))
      (WithLp.toLp 2 (packXUS x u s))
      (EuclideanSpace.single (Sum.inr (Sum.inr (i', r'))) (1 : ℝ)) = 0) ∧
    (∀ i r i' r', fderiv ℝ (P.slackedProgram.eqCon (Sum.inr (i, r)))
      (WithLp.toLp 2 (packXUS x u s))
      (EuclideanSpace.single (Sum.inr (Sum.inr (i', r'))) (1 : ℝ)) =
        if i' = i ∧ r' = r then 1 else 0) := by
  let w : EuclideanSpace ℝ (BlockSlackVar N nx nu m) := WithLp.toLp 2 (packXUS x u s)
  have hf_eq : ∀ i j₁ v, fderiv ℝ (P.slackedProgram.eqCon (Sum.inl (i, j₁))) w v =
      fderiv ℝ (P.eqCon i) (x i, u) (pairSlackXUCLM N nx nu m i v) j₁ := fun i j₁ v ↦ by
    let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) j₁
    have hg := (((P.contDiff_eqCon i).differentiable (by norm_num) _).hasFDerivAt).comp w
      (pairSlackXUCLM N nx nu m i).hasFDerivAt
    have heq : ⇑pj ∘ P.eqCon i ∘ ⇑(pairSlackXUCLM N nx nu m i) =
        P.slackedProgram.eqCon (Sum.inl (i, j₁)) := rfl
    rw [← heq, (pj.hasFDerivAt.comp w hg).fderiv]; rfl
  have hf_ineq : ∀ i r v, fderiv ℝ (P.slackedProgram.eqCon (Sum.inr (i, r))) w v =
      fderiv ℝ (P.ineqCon i) (x i, u) (pairSlackXUCLM N nx nu m i v) r +
        v (Sum.inr (Sum.inr (i, r))) := fun i r v ↦ by
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r
    have hh := (((P.contDiff_ineqCon i).differentiable (by norm_num) _).hasFDerivAt).comp w
      (pairSlackXUCLM N nx nu m i).hasFDerivAt
    have hp := (pr.hasFDerivAt.comp w hh).add
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (i, r)))).hasFDerivAt
    have heq : ⇑pr ∘ P.ineqCon i ∘ ⇑(pairSlackXUCLM N nx nu m i) +
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (i, r)))) =
        P.slackedProgram.eqCon (Sum.inr (i, r)) := rfl
    rw [← heq, hp.fderiv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j₁ i' j₂; rw [hf_eq, pairSlackXUCLM_single_inl]
    by_cases hi : i' = i
    · subst hi; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, BlockNLP.blockEqJacX_apply]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi]
      change (fderiv ℝ (P.eqCon i) (x i, u)) 0 j₁ = 0; simp
  · intro i j₁ i' r'; rw [hf_eq, pairSlackXUCLM_single_inr_inr]; simp
  · intro i r i' r'; rw [hf_ineq, pairSlackXUCLM_single_inr_inr, map_zero, Pi.zero_apply, zero_add]
    change (EuclideanSpace.single (Sum.inr (Sum.inr (i', r'))) (1 : ℝ) :
        EuclideanSpace ℝ (BlockSlackVar N nx nu m)) (Sum.inr (Sum.inr (i, r))) =
      if i' = i ∧ r' = r then 1 else 0
    rw [euclideanSpace_single_apply]
    by_cases hi : i' = i <;> by_cases hr : r' = r <;> simp [hi, hr, Ne.symm]

/-- Any strictly positive interior iterate `(x, u, s) > 0` with invertible scenario state
Jacobians `G_x^i` satisfies LICQ (`Optimization.NonlinearProgram.HasLICQ`) for `P.slackedProgram`.
-/
theorem hasLICQ_slackedProgram_of_pos_of_isUnit {N nx nu m : ℕ} (P : BlockNLP N nx nu m)
    (x : Fin N → Fin nx → ℝ) (u : Fin nu → ℝ) (s : Fin N → Fin m → ℝ)
    (hx : ∀ i j, 0 < x i j) (hu : ∀ k, 0 < u k) (hs : ∀ i r, 0 < s i r)
    (hGx : ∀ i, IsUnit (P.blockEqJacX i (x i) u)) :
    P.slackedProgram.HasLICQ (WithLp.toLp 2 (packXUS x u s)) := by
  let w : EuclideanSpace ℝ (BlockSlackVar N nx nu m) := WithLp.toLp 2 (packXUS x u s)
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  intro dmu dlam hzero hsum
  have hinact : ∀ b : BlockSlackVar N nx nu m, b ∉ P.slackedProgram.activeSet w := by
    intro b hb; rw [NonlinearProgram.mem_activeSet_iff] at hb
    change (WithLp.toLp 2 (packXUS x u s)).ofLp b = 0 at hb
    rcases b with ⟨i, j⟩ | (k | ⟨i, r⟩) <;> [exact (hx i j).ne' hb; exact (hu k).ne' hb;
      exact (hs i r).ne' hb]
  have hdlam : dlam = 0 := funext fun b ↦ hzero b (hinact b)
  rw [hdlam] at hsum; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hsum
  obtain ⟨hg_x, hg_s, hh_s⟩ := fderiv_slackEq_eval P x u s
  have hmu_ineq : ∀ i r, dmu (Sum.inr (i, r)) = 0 := fun i r ↦ by
    have hev := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (BlockSlackVar N nx nu m)) ↦
      L (EuclideanSpace.single (Sum.inr (Sum.inr (i, r))) (1 : ℝ))) hsum
    simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, hg_s, hh_s, ite_and] using hev
  have hmu_eq : ∀ i j, dmu (Sum.inl (i, j)) = 0 := by
    intro i
    have hGt_mul : (P.blockEqJacX i (x i) u)ᵀ *ᵥ (fun j₁ ↦ dmu (Sum.inl (i, j₁))) = 0 := by
      ext j₂
      have hev := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (BlockSlackVar N nx nu m)) ↦
        L (EuclideanSpace.single (Sum.inl (i, j₂)) (1 : ℝ))) hsum
      simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, hmu_ineq, hg_x, Matrix.mulVec,
        dotProduct, mul_comm, BlockNLP.blockEqJacX_apply] using hev
    have hdet : IsUnit ((P.blockEqJacX i (x i) u)ᵀ).det := by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp (hGx i)
    obtain ⟨uGt, huGt⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    have hvec : (fun j₁ ↦ dmu (Sum.inl (i, j₁))) = 0 := by
      have h0 := congr_arg (fun v ↦ (↑(uGt⁻¹) : Matrix (Fin nx) (Fin nx) ℝ) *ᵥ v) hGt_mul
      rw [Matrix.mulVec_mulVec, ← huGt, uGt.inv_mul, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h0
      exact h0
    intro j; exact congr_fun hvec j
  refine ⟨funext ?_, hdlam⟩
  rintro (⟨i, j⟩ | ⟨i, r⟩) <;> [exact hmu_eq i j; exact hmu_ineq i r]

/-- **Joint intended-domain non-vacuity witness (`N = 2, nx = 2, nu = 1, m = 2`)**:
there exists a genuine nonlinear `C^∞` `BlockNLP 2 2 1 2` with scenario-dependent bilinear and
quadratic coupling (`f₀ ≠ f₁`, nonlinear state equalities `(x_{i,0} - u₀, x_{i,1}² + u₀ - 2)`,
nonlinear inequalities `(x_{i,0}² + u₀² - 3, x_{i,1} u₀ - 2)`), strictly positive primal/dual
and barrier variables, and explicit `(y, z, μ)` simultaneously satisfying `HasLICQ` on
`slackedProgram`, `IsHomotopyKKT`, and invertible scenario state Jacobians
`IsUnit (P.blockEqJacX i (x i) u)`. -/
theorem exists_joint_nonvacuity_nonlinear_two_two_one_two :
    ∃ (P : BlockNLP 2 2 1 2) (μ : ℝ)
      (x : Fin 2 → Fin 2 → ℝ) (u : Fin 1 → ℝ) (s : Fin 2 → Fin 2 → ℝ)
      (y : Fin 2 → Fin 2 → ℝ) (z : Fin 2 → Fin 2 → ℝ)
      (lam : Fin 1 → ℝ) (kappa : Fin 2 → Fin 2 → ℝ) (nu_mul : Fin 2 → Fin 2 → ℝ)
      (sigX : Fin 2 → Fin 2 → ℝ) (sigU : Fin 1 → ℝ) (sigS : Fin 2 → Fin 2 → ℝ),
      (∀ i j, 0 < sigX i j) ∧ (∀ k, 0 < sigU k) ∧ (∀ i r, 0 < sigS i r) ∧
      P.slackedProgram.HasLICQ (WithLp.toLp 2 (packXUS x u s)) ∧
      P.IsHomotopyKKT μ x u s y z lam kappa nu_mul ∧
      (∀ i, IsUnit (P.blockEqJacX i (x i) u)) := by
  let px0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  let px1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  let pu0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 9 else 11
  let P : BlockNLP 2 2 1 2 :=
    { obj := fun i xu ↦
        (xu.1 0) ^ 2 / 2 + (xu.1 1) ^ 2 + (xu.2 0) ^ 2 / 2 + xu.1 0 * xu.2 0 - c i * xu.2 0
      eqCon := fun _ xu j ↦ if j = 0 then xu.1 0 - xu.2 0 else (xu.1 1) ^ 2 + xu.2 0 - 2
      ineqCon := fun _ xu r ↦
        if r = 0 then (xu.1 0) ^ 2 + (xu.2 0) ^ 2 - 3 else xu.1 1 * xu.2 0 - 2
      contDiff_obj := fun i ↦
        ((((px0.contDiff.pow 2).div_const 2).add (px1.contDiff.pow 2)).add
          ((pu0.contDiff.pow 2).div_const 2)).add (px0.contDiff.mul pu0.contDiff) |>.sub
            (contDiff_const.mul pu0.contDiff)
      contDiff_eqCon := fun _ ↦ contDiff_pi.mpr fun j ↦ by
        fin_cases j
        · exact px0.contDiff.sub pu0.contDiff
        · exact ((px1.contDiff.pow 2).add pu0.contDiff).sub contDiff_const
      contDiff_ineqCon := fun _ ↦ contDiff_pi.mpr fun r ↦ by
        fin_cases r
        · exact ((px0.contDiff.pow 2).add (pu0.contDiff.pow 2)).sub contDiff_const
        · exact (px1.contDiff.mul pu0.contDiff).sub contDiff_const }
  let μ : ℝ := 2; let x : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let u : Fin 1 → ℝ := fun _ ↦ 1
  let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let y : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then -4 else -1
  let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2; let lam : Fin 1 → ℝ := fun _ ↦ 2
  let kappa : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2; let nu_mul : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
  let sigX : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let sigU : Fin 1 → ℝ := fun _ ↦ 1
  let sigS : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hsq : ∀ (f : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ) p, f p = 1 →
      HasFDerivAt (fun q ↦ (f q) ^ 2) ((2 : ℝ) • f) p := fun f p hf ↦
    (f.hasFDerivAt.pow 2).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [hf])
  have hf_obj : ∀ i, HasFDerivAt (P.obj i)
      ((2 : ℝ) • px0 + (2 : ℝ) • px1 + (2 - c i) • pu0) (x i, u) := fun i ↦ by
    have h1 : HasFDerivAt (fun q ↦ (px0 q) ^ 2 * (2 : ℝ)⁻¹) ((1 : ℝ) • px0) (x i, u) :=
      ((hsq px0 (x i, u) rfl).mul_const (2 : ℝ)⁻¹).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [px0])
    have h2 : HasFDerivAt (fun q ↦ (px1 q) ^ 2) ((2 : ℝ) • px1) (x i, u) := hsq px1 (x i, u) rfl
    have h3 : HasFDerivAt (fun q ↦ (pu0 q) ^ 2 * (2 : ℝ)⁻¹) ((1 : ℝ) • pu0) (x i, u) :=
      ((hsq pu0 (x i, u) rfl).mul_const (2 : ℝ)⁻¹).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [pu0])
    have h4 : HasFDerivAt (fun q ↦ px0 q * pu0 q) (px0 + pu0) (x i, u) :=
      (px0.hasFDerivAt.mul pu0.hasFDerivAt).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [px0, pu0, x, u]; ring)
    have hobj_eq : P.obj i = fun q ↦
        (px0 q) ^ 2 * (2 : ℝ)⁻¹ + (px1 q) ^ 2 + (pu0 q) ^ 2 * (2 : ℝ)⁻¹ +
          px0 q * pu0 q - c i * pu0 q := by
      ext q; simp [P, px0, px1, pu0, div_eq_mul_inv]
    rw [hobj_eq]
    refine ((((h1.add h2).add h3).add h4).sub (pu0.hasFDerivAt.const_mul (c i))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [px0, px1, pu0]; ring
  have hf_eq : ∀ i, HasFDerivAt (P.eqCon i)
      (ContinuousLinearMap.pi fun j : Fin 2 ↦
        if j = 0 then px0 - pu0 else (2 : ℝ) • px1 + pu0) (x i, u) := fun i ↦ by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_; fin_cases j
    · change HasFDerivAt (fun q ↦ px0 q - pu0 q) (px0 - pu0) (x i, u)
      exact px0.hasFDerivAt.sub pu0.hasFDerivAt
    · change HasFDerivAt (fun q ↦ (px1 q) ^ 2 + pu0 q - 2) ((2 : ℝ) • px1 + pu0) (x i, u)
      exact ((hsq px1 (x i, u) rfl).add pu0.hasFDerivAt).sub_const 2
  have hf_ineq : ∀ i, HasFDerivAt (P.ineqCon i)
      (ContinuousLinearMap.pi fun r : Fin 2 ↦
        if r = 0 then (2 : ℝ) • px0 + (2 : ℝ) • pu0 else px1 + pu0) (x i, u) := fun i ↦ by
    refine hasFDerivAt_pi.mpr fun r ↦ ?_; fin_cases r
    · change HasFDerivAt (fun q ↦ (px0 q) ^ 2 + (pu0 q) ^ 2 - 3)
        ((2 : ℝ) • px0 + (2 : ℝ) • pu0) (x i, u)
      exact ((hsq px0 (x i, u) rfl).add (hsq pu0 (x i, u) rfl)).sub_const 3
    · change HasFDerivAt (fun q ↦ px1 q * pu0 q - 2) (px1 + pu0) (x i, u)
      refine ((px1.hasFDerivAt.mul pu0.hasFDerivAt).sub_const 2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [px1, pu0, x, u]; ring
  have hGx_unit : ∀ i, IsUnit (P.blockEqJacX i (x i) u) := fun i ↦ by
    have hM : P.blockEqJacX i (x i) u = Matrix.of (fun j₁ j₂ : Fin 2 ↦
        if j₁ = 0 ∧ j₂ = 0 then (1 : ℝ) else if j₁ = 1 ∧ j₂ = 1 then 2 else 0) := by
      ext j₁ j₂; rw [BlockNLP.blockEqJacX_apply, (hf_eq i).fderiv]
      fin_cases j₁ <;> fin_cases j₂ <;> simp [px0, px1, pu0]
    rw [hM, Matrix.isUnit_iff_isUnit_det]
    have hdet : (Matrix.of (fun j₁ j₂ : Fin 2 ↦
        if j₁ = 0 ∧ j₂ = 0 then (1 : ℝ) else if j₁ = 1 ∧ j₂ = 1 then 2 else 0)).det = 2 := by
      rw [Matrix.det_fin_two]; norm_num
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hLICQ : P.slackedProgram.HasLICQ (WithLp.toLp 2 (packXUS x u s)) :=
    hasLICQ_slackedProgram_of_pos_of_isUnit P x u s
      (fun _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) hGx_unit
  have hHom : P.IsHomotopyKKT μ x u s y z lam kappa nu_mul := by
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, BlockNLP.gradObjX_apply,
        BlockNLP.blockEqJacX_apply, BlockNLP.blockIneqJacX_apply, (hf_obj i).fderiv,
        (hf_eq i).fderiv, (hf_ineq i).fderiv, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_two]
      fin_cases j <;> simp [px0, px1, pu0, y, z, kappa]; norm_num
    · ext k; obtain rfl := Fin.eq_zero k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, BlockNLP.gradObjU_apply,
        BlockNLP.blockEqJacU_apply, BlockNLP.blockIneqJacU_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
      simp_rw [(hf_obj _).fderiv, (hf_eq _).fderiv, (hf_ineq _).fderiv]
      simp [px0, px1, pu0, c, y, z, lam]; norm_num
    · intro i; ext r; simp [z, nu_mul]
    · intro i; ext j; fin_cases j <;> simp [P, x, u]; norm_num
    · intro i; ext r; fin_cases r <;> simp [P, x, u, s] <;> norm_num
    · intro i j; simp [x, kappa, μ]
    · intro i r; simp [s, nu_mul, μ]
    · intro k; simp [u, lam, μ]
  exact ⟨P, μ, x, u, s, y, z, lam, kappa, nu_mul, sigX, sigU, sigS,
    fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, hLICQ, hHom, hGx_unit⟩

end NonVacuity

end Papers.arxiv_2301_04869
