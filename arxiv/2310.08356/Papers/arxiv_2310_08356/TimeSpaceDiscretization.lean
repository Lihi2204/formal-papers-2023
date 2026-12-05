module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Papers.arxiv_2310_08356.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.Order

/-!
# Time and Space Discretization for `arXiv:2310.08356v1`

Formalization of Sections 4.1–4.2 (`main6.tex`, `arXiv:2310.08356v1`,
lines 613–858) under standard Lean axioms: first-order IMEX projection and `T = (Δt Ω)⁻¹` inversion
(Sec. 4.1.1); DeC cancellation, `O(Δt)` consistency uniform in `Ωhat`, Lipschitz contraction,
uniform-in-`ε` coercivity, `O(Δt^m)` / `O(Δt^{\min(q, M)})` convergence, conservation, stiffly
accurate readout, explicit `T̂` inversion, Lobatto IIIA singularity, and `(T̂ + Â)` stage
invertibility for singular `T̂` (Sec. 4.1.2); Lobatto IIIC (`q = 2, 4, 6`) and IIIA (`q = 2, 4`)
order, `(diag(b) A + Aᵀ diag(b)).PosSemidef`, and stage invertibility (Sec. 4.1.3); and plane-wave
symbols, Taylor accuracy, and moment commutation of `deltaX1`, `deltaX2`, `deltaX4` (Sec. 4.2).

## Main declarations
- `firstOrderIMEX_macro`, `firstOrderIMEX_solve_via_inv`, `firstOrderIMEX_inviscid_limit`.
- `decL1_sub_decL2`, `decL2_sub_decL1_eq_smul`, `decL2_sub_decL1_norm_le`,
  `decL2_sub_decL1_isBigO`, `decL1_sub_decL2_lipschitz`, `decL1_coercive_of_bound`,
  `decL1_coercive_uniform_stiff`, `dec_iter_sub_le_pow`, `dec_iter_sub_exact_min_le`,
  `dec_iter_sub_exact_succ_min_le`, `dec_iteration_iff`, `dec_macro_conservation`,
  `dec_explicit_paper_of_isUnit`, `dec_solve_via_inv`, `dec_inviscid_limit`,
  `lobattoIIIA_add_stageCoeffMat_det_zero`,
  `stageBlockDiag_add_stageCoeffMat_isUnit_of_posDef_symm`,
  `stageBlockDiag_add_stageCoeffMat_isUnit_of_diag_nonneg`.
- `lobattoIIIC2_hasQuadratureOrder`, `lobattoIIIC4_hasQuadratureOrder`,
  `lobattoIIIC6_hasQuadratureOrder`, `lobattoIIIC2_diag_weights_mul_matrix_posSemidef`,
  `lobattoIIIC4_diag_weights_mul_matrix_posSemidef`,
  `lobattoIIIC6_diag_weights_mul_matrix_posSemidef`,
  `lobattoIIIC2_add_stageCoeffMat_isUnit_of_posDef_symm`,
  `lobattoIIIC4_add_stageCoeffMat_isUnit_of_posDef_symm`,
  `lobattoIIIC6_add_stageCoeffMat_isUnit_of_posDef_symm`,
  `lobattoIIIC2_add_stageCoeffMat_isUnit_of_diag_nonneg`,
  `lobattoIIIC4_add_stageCoeffMat_isUnit_of_diag_nonneg`,
  `lobattoIIIC6_add_stageCoeffMat_isUnit_of_diag_nonneg`, `deltaX1_taylor_order_one`,
  `deltaX2_taylor_order_two`, `deltaX4_taylor_order_four`, `blockProj_mulVec_deltaX4`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, lines 613–858;
  `deltaX2_planeWave_nonneg` derives the true symbol `fourierSymbol2`).
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Kronecker Matrix Topology

/-! ### Block Projections and Stagewise Kronecker Operators -/

section BlockOperators

/-- Stagewise block-diagonal matrix `diag(Ω_0, ..., Ω_{s-1})` on `Fin s × (Fin k × Fin p)`. -/
@[expose] def stageBlockDiag {s k p : ℕ}
    (Ω : Fin s → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ) :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then Ω i.1 i.2 j.2 else 0

lemma stageBlockDiag_def {s k p : ℕ}
    (Ω : Fin s → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ) :
    stageBlockDiag Ω = Matrix.of fun i j ↦ if i.1 = j.1 then Ω i.1 i.2 j.2 else 0 := rfl

@[simp, grind =]
lemma stageBlockDiag_apply {s k p : ℕ}
    (Ω : Fin s → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ) (i j : Fin s × (Fin k × Fin p)) :
    stageBlockDiag Ω i j = if i.1 = j.1 then Ω i.1 i.2 j.2 else 0 := rfl

/-- Applying `stageBlockDiag Ω` acts stagewise on each block `r : Fin s`. -/
@[simp, grind =]
theorem stageBlockDiag_mulVec {s k p : ℕ}
    (Ω : Fin s → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (v : Fin s × (Fin k × Fin p) → ℝ) (r : Fin s) (i : Fin k × Fin p) :
    (stageBlockDiag Ω *ᵥ v) (r, i) = (Ω r *ᵥ fun j ↦ v (r, j)) i := by
  simp only [Matrix.mulVec, dotProduct, stageBlockDiag_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single r (fun _ _ hr' ↦ by simp [hr'.symm])
    (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp

/-- Applying `stageBlockProj s k p` acts by `blockProj k p` on each stage `r : Fin s`. -/
@[simp, grind =]
theorem stageBlockProj_mulVec {s k p : ℕ} (v : Fin s × (Fin k × Fin p) → ℝ)
    (r : Fin s) (l : Fin p) :
    (stageBlockProj s k p *ᵥ v) (r, l) = (blockProj k p *ᵥ fun i ↦ v (r, i)) l := by
  simp only [stageBlockProj_def, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun _ _ hr' ↦ by simp [hr'.symm])
    (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp

private lemma blockProj_mul_blockCollisionMatrix_aux (k p : ℕ)
    (Ωtilde : Matrix (Fin p) (Fin p) ℝ) :
    blockProj k p * blockCollisionMatrix k Ωtilde = Ωtilde * blockProj k p := by
  ext i j
  simp only [Matrix.mul_apply, blockProj_apply, blockCollisionMatrix_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  have hL : (∑ x : Fin k, ∑ y : Fin p,
      (if i = y then (1 : ℝ) else 0) * ((if x = j.1 then (1 : ℝ) else 0) * Ωtilde y j.2)) =
      Ωtilde i j.2 := by
    rw [Finset.sum_eq_single j.1 (fun _ _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ j.1) h)]
    simp [Finset.sum_ite_eq]
  exact hL.trans (by simp [Finset.sum_ite_eq'])

/-- Action of `blockProj k p` on a block-diagonal collision vector:
`ℙ (Ω *ᵥ v) = Ωtilde *ᵥ (ℙ v)` for `Ω = blockCollisionMatrix k Ωtilde`. -/
theorem blockProj_mulVec_blockCollisionMatrix (k p : ℕ) (Ωtilde : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin k × Fin p → ℝ) :
    blockProj k p *ᵥ (blockCollisionMatrix k Ωtilde *ᵥ v) = Ωtilde *ᵥ (blockProj k p *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, blockProj_mul_blockCollisionMatrix_aux, ← Matrix.mulVec_mulVec]

/-- Stagewise projector `P̂ = I_s ⊗ ℙ` intertwines `Â = Δt (A ⊗ I_{kp})` with `Δt (A ⊗ I_p)`. -/
theorem stageBlockProj_mul_stageCoeffMat {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    stageBlockProj s k p * stageCoeffMat T dt k p =
      (dt • (T.matrix ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))) * stageBlockProj s k p := by
  rw [stageBlockProj_def, stageCoeffMat_def, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul]

private lemma stageCoeffMat_mulVec {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ)
    (V : Fin s × (Fin k × Fin p) → ℝ) (r : Fin s) (i : Fin k × Fin p) :
    (stageCoeffMat T dt k p *ᵥ V) (r, i) = dt * ∑ q : Fin s, T.matrix r q * V (q, i) := by
  simp only [stageCoeffMat_def, Matrix.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [Matrix.kroneckerMap_apply,
    Matrix.one_apply_ne hj.symm]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [Matrix.kroneckerMap_apply, mul_assoc]

private lemma stageVelMat_mulVec {s k p : ℕ} (a : Fin k → ℝ)
    (V : Fin s × (Fin k × Fin p) → ℝ) (q : Fin s) (i : Fin k × Fin p) :
    (stageVelMat s a p *ᵥ V) (q, i) = (kineticVelMatrix a p *ᵥ fun j ↦ V (q, j)) i := by
  simp only [stageVelMat_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single q (fun _ _ hq' ↦ by simp [Matrix.one_apply_ne hq'.symm])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  simp [Matrix.one_apply]

end BlockOperators

/-! ### Section 4.1.1: First-Order IMEX Scheme -/

section FirstOrderIMEX

/-- **Macroscopic projection of the first-order IMEX scheme** (`main6.tex`, Sec. 4.1.1):
from `F₁ - F₀ + Δt Λ δF₀ = (Δt Ω) (M - F₁)` with `ℙ Ω = Ωtilde ℙ` and `ℙ M = ℙ F₁`, the
macroscopic conserved vector updates explicitly as `ℙ F₁ = ℙ F₀ - Δt ℙ (Λ δF₀)`. -/
theorem firstOrderIMEX_macro {k p : ℕ}
    {Ω : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {Ωtilde : Matrix (Fin p) (Fin p) ℝ}
    {Λ : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {dt : ℝ}
    {F₀ F₁ δF₀ M : Fin k × Fin p → ℝ}
    (hΩ : blockProj k p * Ω = Ωtilde * blockProj k p)
    (hM : blockProj k p *ᵥ M = blockProj k p *ᵥ F₁)
    (heq : F₁ - F₀ + dt • (Λ *ᵥ δF₀) = (dt • Ω) *ᵥ (M - F₁)) :
    blockProj k p *ᵥ F₁ = blockProj k p *ᵥ F₀ - dt • (blockProj k p *ᵥ (Λ *ᵥ δF₀)) := by
  have hP := congrArg (blockProj k p *ᵥ ·) heq
  have hRHS : blockProj k p *ᵥ ((dt • Ω) *ᵥ (M - F₁)) = 0 := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hM, sub_self, Matrix.mulVec_zero, smul_zero]
  rw [hRHS, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul] at hP
  ext l; have hl := congr_fun hP l
  simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hl ⊢; linarith

/-- Specialization of `firstOrderIMEX_macro` for `Ω = blockCollisionMatrix k Ωtilde`. -/
theorem firstOrderIMEX_macro_blockCollision {k p : ℕ} {Ωtilde : Matrix (Fin p) (Fin p) ℝ}
    {Λ : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {dt : ℝ}
    {F₀ F₁ δF₀ M : Fin k × Fin p → ℝ}
    (hM : blockProj k p *ᵥ M = blockProj k p *ᵥ F₁)
    (heq : F₁ - F₀ + dt • (Λ *ᵥ δF₀) =
      (dt • blockCollisionMatrix k Ωtilde) *ᵥ (M - F₁)) :
    blockProj k p *ᵥ F₁ = blockProj k p *ᵥ F₀ - dt • (blockProj k p *ᵥ (Λ *ᵥ δF₀)) :=
  firstOrderIMEX_macro (blockProj_mul_blockCollisionMatrix_aux k p Ωtilde) hM heq

/-- **Explicit inversion of the first-order IMEX scheme via inverse collision matrix `T`**:
valid without assuming `T` is invertible whenever `1 + T` is nonsingular. -/
theorem firstOrderIMEX_solve_via_inv {k p : ℕ}
    {T Λ : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {dt : ℝ}
    {F₀ F₁ δF₀ M : Fin k × Fin p → ℝ} (hdet : IsUnit (1 + T).det) :
    (1 + T) *ᵥ F₁ = T *ᵥ (F₀ - dt • (Λ *ᵥ δF₀)) + M ↔
      F₁ = (1 + T)⁻¹ *ᵥ (T *ᵥ (F₀ - dt • (Λ *ᵥ δF₀)) + M) :=
  ⟨fun h ↦ by have hm := congrArg ((1 + T)⁻¹ *ᵥ ·) h
              rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hm,
   fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

/-- Equivalence between the `Ω`-formulation and `T = (Δt Ω)⁻¹` when `Δt Ω` is invertible. -/
theorem firstOrderIMEX_eq_iff_inv {k p : ℕ}
    {Ω Λ : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {dt : ℝ}
    {F₀ F₁ δF₀ M : Fin k × Fin p → ℝ} (hΩ : IsUnit (dt • Ω).det) :
    F₁ - F₀ + dt • (Λ *ᵥ δF₀) = (dt • Ω) *ᵥ (M - F₁) ↔
      (1 + (dt • Ω)⁻¹) *ᵥ F₁ = (dt • Ω)⁻¹ *ᵥ (F₀ - dt • (Λ *ᵥ δF₀)) + M := by
  let T := (dt • Ω)⁻¹
  constructor
  · intro h
    have hmul := congrArg (T *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΩ, Matrix.one_mulVec,
      show F₁ - F₀ + dt • (Λ *ᵥ δF₀) = F₁ - (F₀ - dt • (Λ *ᵥ δF₀)) by abel,
      Matrix.mulVec_sub T F₁] at hmul
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    ext l; have hl := congr_fun hmul l; simp only [Pi.add_apply, Pi.sub_apply] at hl ⊢; linarith
  · intro h
    have hmul := congrArg ((dt • Ω) *ᵥ ·) h
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΩ,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    rw [Matrix.mulVec_sub]
    ext l; have hl := congr_fun hmul l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hl ⊢; linarith

/-- Combined explicit solution `(1 + (Δt Ω)⁻¹)⁻¹ *ᵥ (...)` when `Δt Ω` and `1 + (Δt Ω)⁻¹`
are invertible. -/
theorem firstOrderIMEX_solve_of_isUnit {k p : ℕ}
    {Ω Λ : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {dt : ℝ}
    {F₀ F₁ δF₀ M : Fin k × Fin p → ℝ} (hΩ : IsUnit (dt • Ω).det)
    (h1 : IsUnit (1 + (dt • Ω)⁻¹).det) :
    F₁ - F₀ + dt • (Λ *ᵥ δF₀) = (dt • Ω) *ᵥ (M - F₁) ↔
      F₁ = (1 + (dt • Ω)⁻¹)⁻¹ *ᵥ ((dt • Ω)⁻¹ *ᵥ (F₀ - dt • (Λ *ᵥ δF₀)) + M) :=
  (firstOrderIMEX_eq_iff_inv hΩ).trans (firstOrderIMEX_solve_via_inv h1)

/-- Inviscid limit `T = 0` of the first-order IMEX explicit formula yields `F₁ = M`. -/
theorem firstOrderIMEX_inviscid_limit {k p : ℕ}
    (Λ : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ) (dt : ℝ)
    (F₀ δF₀ M : Fin k × Fin p → ℝ) :
    (1 + (0 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ))⁻¹ *ᵥ
        ((0 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ) *ᵥ (F₀ - dt • (Λ *ᵥ δF₀)) + M) = M := by
  simp

/-- Macroscopic conservation from the `T`-formulation when `T = blockCollisionMatrix k Ttilde`
and `1 + Ttilde` is nonsingular (covering singular `Ttilde` such as Navier–Stokes). -/
theorem firstOrderIMEX_macro_of_inv_form {k p : ℕ}
    {Ttilde : Matrix (Fin p) (Fin p) ℝ}
    {Λ : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {dt : ℝ}
    {F₀ F₁ δF₀ M : Fin k × Fin p → ℝ} (h1T : IsUnit (1 + Ttilde).det)
    (hM : blockProj k p *ᵥ M =
      blockProj k p *ᵥ F₀ - dt • (blockProj k p *ᵥ (Λ *ᵥ δF₀)))
    (heq : (1 + blockCollisionMatrix k Ttilde) *ᵥ F₁ =
      blockCollisionMatrix k Ttilde *ᵥ (F₀ - dt • (Λ *ᵥ δF₀)) + M) :
    blockProj k p *ᵥ F₁ = blockProj k p *ᵥ F₀ - dt • (blockProj k p *ᵥ (Λ *ᵥ δF₀)) := by
  have hP := congrArg (blockProj k p *ᵥ ·) heq
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    blockProj_mulVec_blockCollisionMatrix, blockProj_mulVec_blockCollisionMatrix, hM] at hP
  have hP' : (1 + Ttilde) *ᵥ (blockProj k p *ᵥ F₁) =
      (1 + Ttilde) *ᵥ (blockProj k p *ᵥ F₀ - dt • (blockProj k p *ᵥ (Λ *ᵥ δF₀))) := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul] at hP ⊢
    ext l; have hl := congr_fun hP l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢; linarith
  have hinv := congrArg ((1 + Ttilde)⁻¹ *ᵥ ·) hP'
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h1T, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h1T, Matrix.one_mulVec] at hinv

end FirstOrderIMEX

/-! ### Section 4.1.2: High-Order IMEX Runge–Kutta Schemes with Deferred Correction -/

section HighOrderDeC

/-- **Stiff-term cancellation in `ℒ¹ - ℒ²`** (`main6.tex`, Eq. (744)). -/
theorem decL1_sub_decL2 {s k p : ℕ}
    (Ahat Chat Λhat Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) :
    decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ Fhat -
        decL2 Ahat Λhat Ωhat δx Mhat Fhat₀ Fhat =
      Chat *ᵥ (Λhat *ᵥ δx Fhat₀) - Ahat *ᵥ (Λhat *ᵥ δx Fhat) := by
  rw [decL1_def, decL2_def]; abel

/-- **Deferred correction iteration equivalence** (`main6.tex`, Eq. `(eq:DeC_scheme)`):
`ℒ¹(Fnext) = ℒ¹(Fp) - ℒ²(Fp)` iff `Fnext - Â ΩhatNext (M̂(Fnext) - Fnext) = F̂₀ - Â Λ̂ δ_x(Fp)`. -/
theorem dec_iteration_iff {s k p : ℕ}
    (Ahat Chat Λhat ΩhatNext ΩhatP :
      Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fp Fnext : Fin s × (Fin k × Fin p) → ℝ) :
    decL1 Ahat Chat Λhat ΩhatNext δx Mhat Fhat₀ Fnext =
        decL1 Ahat Chat Λhat ΩhatP δx Mhat Fhat₀ Fp -
          decL2 Ahat Λhat ΩhatP δx Mhat Fhat₀ Fp ↔
      Fnext - Ahat *ᵥ (ΩhatNext *ᵥ (Mhat Fnext - Fnext)) =
        Fhat₀ - Ahat *ᵥ (Λhat *ᵥ δx Fp) := by
  rw [decL1_sub_decL2, decL1_def]
  constructor <;> intro h <;>
    (ext i; have hi := congr_fun h i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith)

/-- Abstract `DeferredCorrection.IsIteration` specialization for fixed collision matrix `Ω̂`. -/
theorem dec_isIteration_step {s k p : ℕ}
    {Ahat Chat Λhat Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ}
    {δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ)}
    {Fhat₀ : Fin s × (Fin k × Fin p) → ℝ}
    {Fseq : ℕ → Fin s × (Fin k × Fin p) → ℝ}
    (hiter : DeferredCorrection.IsIteration
      (decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀) (decL2 Ahat Λhat Ωhat δx Mhat Fhat₀) Fseq)
    (m : ℕ) :
    Fseq (m + 1) - Ahat *ᵥ (Ωhat *ᵥ (Mhat (Fseq (m + 1)) - Fseq (m + 1))) =
      Fhat₀ - Ahat *ᵥ (Λhat *ᵥ δx (Fseq m)) :=
  (dec_iteration_iff Ahat Chat Λhat Ωhat Ωhat δx Mhat Fhat₀ (Fseq m) (Fseq (m + 1))).mp
    (DeferredCorrection.isIteration_iff.mp hiter m)

/-- Vanishing of `P̂ (Â (Ω̂ (M̂ - F̂)))` for stagewise block-diagonal MRT collision matrices
`Ω̂ = diag_r (I_k ⊗ Ωtilde_r)` preserving stagewise moments `ℙ M_r = ℙ F_r`. -/
theorem stageBlockProj_mulVec_stageCoeffMat_collision {s k p : ℕ}
    (T : ButcherTableau s) (dt : ℝ) (Ωtilde : Fin s → Matrix (Fin p) (Fin p) ℝ)
    {Mnext Fnext : Fin s × (Fin k × Fin p) → ℝ}
    (hM : ∀ r : Fin s,
      blockProj k p *ᵥ (fun i ↦ Mnext (r, i)) = blockProj k p *ᵥ (fun i ↦ Fnext (r, i))) :
    stageBlockProj s k p *ᵥ
      (stageCoeffMat T dt k p *ᵥ
        (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r)) *ᵥ (Mnext - Fnext))) = 0 := by
  rw [Matrix.mulVec_mulVec, stageBlockProj_mul_stageCoeffMat, ← Matrix.mulVec_mulVec]
  have hP0 : stageBlockProj s k p *ᵥ
      (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r)) *ᵥ (Mnext - Fnext)) = 0 := by
    ext ⟨r, l⟩
    rw [stageBlockProj_mulVec]
    have hfun : (fun i ↦
        (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r)) *ᵥ (Mnext - Fnext)) (r, i)) =
        blockCollisionMatrix k (Ωtilde r) *ᵥ ((fun i ↦ Mnext (r, i)) - (fun i ↦ Fnext (r, i))) := by
      ext i; rw [stageBlockDiag_mulVec]; rfl
    rw [hfun, blockProj_mulVec_blockCollisionMatrix, Matrix.mulVec_sub, hM r,
      sub_self, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply]
  rw [hP0, Matrix.mulVec_zero]

/-- **Stagewise macroscopic conservation for DeC** (`main6.tex`, Eq. `(eq:DeC_macros)`). -/
theorem dec_macro_conservation {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ)
    (Chat Λhat ΩhatP : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (Ωtilde : Fin s → Matrix (Fin p) (Fin p) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fp Fnext : Fin s × (Fin k × Fin p) → ℝ)
    (hM : ∀ r : Fin s,
      blockProj k p *ᵥ (fun i ↦ Mhat Fnext (r, i)) =
        blockProj k p *ᵥ (fun i ↦ Fnext (r, i)))
    (hiter : decL1 (stageCoeffMat T dt k p) Chat Λhat
        (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r))) δx Mhat Fhat₀ Fnext =
      decL1 (stageCoeffMat T dt k p) Chat Λhat ΩhatP δx Mhat Fhat₀ Fp -
        decL2 (stageCoeffMat T dt k p) Λhat ΩhatP δx Mhat Fhat₀ Fp) :
    stageBlockProj s k p *ᵥ Fnext =
      stageBlockProj s k p *ᵥ Fhat₀ -
        stageBlockProj s k p *ᵥ (stageCoeffMat T dt k p *ᵥ (Λhat *ᵥ δx Fp)) := by
  have heq := (dec_iteration_iff _ _ _ _ _ _ _ _ _ _).mp hiter
  have hP := congrArg (stageBlockProj s k p *ᵥ ·) heq
  rwa [Matrix.mulVec_sub (stageBlockProj s k p) Fnext,
    stageBlockProj_mulVec_stageCoeffMat_collision T dt Ωtilde hM, sub_zero,
    Matrix.mulVec_sub] at hP

private lemma stageNodeMat_mulVec {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ)
    (V : Fin s × (Fin k × Fin p) → ℝ) (r : Fin s) (i : Fin k × Fin p) :
    (stageNodeMat T dt k p *ᵥ V) (r, i) = dt * (T.nodes r * V (r, i)) := by
  simp only [stageNodeMat_def, Matrix.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun _ _ h ↦ by
    simp [Matrix.kroneckerMap_apply, h.symm]) (fun h ↦ absurd (Finset.mem_univ r) h)]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Matrix.kroneckerMap_apply,
    Matrix.one_apply_ne h.symm]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [Matrix.kroneckerMap_apply, mul_assoc]

private lemma norm_stageCoeffMat_stageVelMat_mulVec_le {s k p : ℕ} (T : ButcherTableau s)
    (dt : ℝ) (a : Fin k → ℝ) (V : Fin s × (Fin k × Fin p) → ℝ) {a_max : ℝ}
    (ha0 : 0 ≤ a_max) (ha : ∀ q : Fin k, |a q| ≤ a_max) :
    ‖stageCoeffMat T dt k p *ᵥ (stageVelMat s a p *ᵥ V)‖ ≤
      T.rowSumNorm * a_max * |dt| * ‖V‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity [T.rowSumNorm_nonneg])]
  rintro ⟨r, i⟩; rw [Real.norm_eq_abs, stageCoeffMat_mulVec, abs_mul]
  calc |dt| * |∑ q : Fin s, T.matrix r q * (stageVelMat s a p *ᵥ V) (q, i)|
      ≤ |dt| * ∑ q : Fin s, |T.matrix r q| * (a_max * ‖V‖) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun q _ ↦ by
            rw [abs_mul, stageVelMat_mulVec, kineticVelMatrix_mulVec, abs_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i.1)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm V (q, i))
              (abs_nonneg _) ha0) (abs_nonneg _))) (abs_nonneg dt)
    _ ≤ T.rowSumNorm * a_max * |dt| * ‖V‖ := by
        rw [← Finset.sum_mul]; linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (T.sum_abs_matrix_le_rowSumNorm r) (mul_nonneg ha0 (norm_nonneg V))) (abs_nonneg dt)]

private lemma norm_stageNodeMat_one_stageVelMat_mulVec_le {s k p : ℕ} (T : ButcherTableau s)
    (a : Fin k → ℝ) (V : Fin s × (Fin k × Fin p) → ℝ) {C_c a_max : ℝ} (hCc : 0 ≤ C_c)
    (hc : ∀ r : Fin s, |T.nodes r| ≤ C_c) (ha0 : 0 ≤ a_max) (ha : ∀ q : Fin k, |a q| ≤ a_max) :
    ‖stageNodeMat T 1 k p *ᵥ (stageVelMat s a p *ᵥ V)‖ ≤ C_c * a_max * ‖V‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; rintro ⟨r, i⟩
  rw [Real.norm_eq_abs, stageNodeMat_mulVec, one_mul, stageVelMat_mulVec, kineticVelMatrix_mulVec,
    abs_mul, abs_mul, mul_assoc C_c]
  exact mul_le_mul (hc r) (mul_le_mul (ha i.1)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm V (r, i))
    (abs_nonneg _) ha0) (by positivity) hCc

/-- **Exact `Δt` factorization of `ℒ²(F̂) - ℒ¹(F̂)`** (`main6.tex`, Sec. 4.1, Property (5)):
the stiff collision matrix `Ωhat` cancels identically, leaving a pure `dt • (...)` transport
difference. -/
theorem decL2_sub_decL1_eq_smul {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ) (a : Fin k → ℝ)
    (Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) :
    decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀ Fhat -
        decL1 (stageCoeffMat T dt k p) (stageNodeMat T dt k p)
          (stageVelMat s a p) Ωhat δx Mhat Fhat₀ Fhat =
      dt • (stageCoeffMat T 1 k p *ᵥ (stageVelMat s a p *ᵥ δx Fhat) -
        stageNodeMat T 1 k p *ᵥ (stageVelMat s a p *ᵥ δx Fhat₀)) := by
  have hA : stageCoeffMat T dt k p *ᵥ (stageVelMat s a p *ᵥ δx Fhat) =
      dt • (stageCoeffMat T 1 k p *ᵥ (stageVelMat s a p *ᵥ δx Fhat)) := by
    rw [stageCoeffMat_def, stageCoeffMat_def, one_smul, Matrix.smul_mulVec]
  have hC : stageNodeMat T dt k p *ᵥ (stageVelMat s a p *ᵥ δx Fhat₀) =
      dt • (stageNodeMat T 1 k p *ᵥ (stageVelMat s a p *ᵥ δx Fhat₀)) := by
    rw [stageNodeMat_def, stageNodeMat_def, one_smul, Matrix.smul_mulVec]
  rw [decL2_def, decL1_def, hA, hC, smul_sub]; abel

/-- **Explicit `Ωhat`-uniform `O(Δt)` norm bound for `ℒ²(F̂) - ℒ¹(F̂)`** (`main6.tex`,
Sec. 4.1, Property (5)). -/
theorem decL2_sub_decL1_norm_le {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ) (a : Fin k → ℝ)
    (Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) {C_c a_max B_δ : ℝ}
    (hCc : 0 ≤ C_c) (hc : ∀ r : Fin s, |T.nodes r| ≤ C_c)
    (ha0 : 0 ≤ a_max) (ha : ∀ q : Fin k, |a q| ≤ a_max)
    (_hB0 : 0 ≤ B_δ) (hδ : ‖δx Fhat‖ ≤ B_δ) (hδ₀ : ‖δx Fhat₀‖ ≤ B_δ) :
    ‖decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀ Fhat -
        decL1 (stageCoeffMat T dt k p) (stageNodeMat T dt k p)
          (stageVelMat s a p) Ωhat δx Mhat Fhat₀ Fhat‖ ≤
      ((T.rowSumNorm + C_c) * a_max * B_δ) * |dt| := by
  rw [decL2_sub_decL1_eq_smul, norm_smul, Real.norm_eq_abs, mul_comm |dt|]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg dt)
  have h1 := norm_stageCoeffMat_stageVelMat_mulVec_le T 1 a (δx Fhat) ha0 ha
  rw [abs_one, mul_one] at h1
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hδ (mul_nonneg T.rowSumNorm_nonneg ha0))
  have h2 := (norm_stageNodeMat_one_stageVelMat_mulVec_le T a (δx Fhat₀) hCc hc ha0 ha).trans
    (mul_le_mul_of_nonneg_left hδ₀ (mul_nonneg hCc ha0))
  linarith

/-- **Asymptotic `O(Δt)` consistency of `ℒ² - ℒ¹`** (`main6.tex`, Sec. 4.1, Property (5))
uniformly for any `dt`-dependent collision matrix `Ωhat dt`. -/
theorem decL2_sub_decL1_isBigO {s k p : ℕ} (T : ButcherTableau s) (a : Fin k → ℝ)
    (Ωhat : ℝ → Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) :
    (fun dt : ℝ ↦
        decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) (Ωhat dt) δx Mhat Fhat₀ Fhat -
          decL1 (stageCoeffMat T dt k p) (stageNodeMat T dt k p)
            (stageVelMat s a p) (Ωhat dt) δx Mhat Fhat₀ Fhat) =O[𝓝 0] id :=
  Asymptotics.IsBigO.of_bound
    ((T.rowSumNorm + ∑ r : Fin s, |T.nodes r|) * (∑ q : Fin k, |a q|) * max ‖δx Fhat‖ ‖δx Fhat₀‖)
    (Filter.Eventually.of_forall fun dt ↦ by
      simpa [Real.norm_eq_abs] using decL2_sub_decL1_norm_le T dt a (Ωhat dt) δx Mhat Fhat₀ Fhat
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (fun r ↦ Finset.single_le_sum (fun x _ ↦ abs_nonneg (T.nodes x)) (Finset.mem_univ r))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (fun q ↦ Finset.single_le_sum (fun x _ ↦ abs_nonneg (a x)) (Finset.mem_univ q))
        ((norm_nonneg _).trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _))

/-- **Exact `O(Δt)` Lipschitz contraction of `ℒ¹ - ℒ²`** independent of `Ωhat`. -/
theorem decL1_sub_decL2_lipschitz {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ)
    (Chat Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ) (a : Fin k → ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ : Fin s × (Fin k × Fin p) → ℝ) {a_max L_δ : ℝ} (ha0 : 0 ≤ a_max)
    (ha : ∀ q : Fin k, |a q| ≤ a_max) (_hL0 : 0 ≤ L_δ)
    (hδ : ∀ u v : Fin s × (Fin k × Fin p) → ℝ, ‖δx u - δx v‖ ≤ L_δ * ‖u - v‖)
    (u v : Fin s × (Fin k × Fin p) → ℝ) :
    ‖(decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ u -
          decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀ u) -
        (decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ v -
          decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀ v)‖ ≤
      (T.rowSumNorm * a_max * L_δ * |dt|) * ‖u - v‖ := by
  rw [decL1_sub_decL2, decL1_sub_decL2, sub_sub_sub_cancel_left, ← Matrix.mulVec_sub,
    ← Matrix.mulVec_sub]
  calc ‖stageCoeffMat T dt k p *ᵥ (stageVelMat s a p *ᵥ (δx v - δx u))‖
      ≤ T.rowSumNorm * a_max * |dt| * ‖δx v - δx u‖ :=
        norm_stageCoeffMat_stageVelMat_mulVec_le T dt a (δx v - δx u) ha0 ha
    _ ≤ T.rowSumNorm * a_max * |dt| * (L_δ * ‖v - u‖) := mul_le_mul_of_nonneg_left (hδ v u)
        (mul_nonneg (mul_nonneg T.rowSumNorm_nonneg ha0) (abs_nonneg dt))
    _ = (T.rowSumNorm * a_max * L_δ * |dt|) * ‖u - v‖ := by rw [norm_sub_rev]; ring

/-- **Coercivity of `ℒ¹` in the Lipschitz collision regime** (`0 < 1 - θ` whenever `θ < 1`). -/
theorem decL1_coercive_of_bound {s k p : ℕ}
    (Ahat Chat Λhat Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ u v : Fin s × (Fin k × Fin p) → ℝ) {θ : ℝ}
    (hbound : ‖Ahat *ᵥ (Ωhat *ᵥ ((Mhat u - u) - (Mhat v - v)))‖ ≤ θ * ‖u - v‖) :
    (1 - θ) * ‖u - v‖ ≤
      ‖decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ u -
        decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ v‖ := by
  rw [show decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ u - decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ v =
    (u - v) - Ahat *ᵥ (Ωhat *ᵥ ((Mhat u - u) - (Mhat v - v))) by
      simp only [decL1_def, Matrix.mulVec_sub]; abel]
  linarith [norm_sub_norm_le (u - v) (Ahat *ᵥ (Ωhat *ᵥ ((Mhat u - u) - (Mhat v - v))))]

/-- **Uniform-in-`ε` coercivity of `ℒ¹` in the stiff relaxation regime** (`main6.tex`, Sec. 4.1):
using `stageBlockProj_mulVec_stageCoeffMat_collision` to eliminate the stiff relaxation term in
macroscopic coordinates, `‖(1 + Â Ω̂)⁻¹‖ ≤ C₁` and `‖(1 + Â Ω̂)⁻¹ (Â Ω̂)‖ ≤ C₂` yield the positive
coercivity constant `(C₁ + C₂ * L_M * k)⁻¹` whenever `0 < C₁ + C₂ * L_M * k`. -/
theorem decL1_coercive_uniform_stiff {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ)
    (Chat Λhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (Ωtilde : Fin s → Matrix (Fin p) (Fin p) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (M_mac : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (Fhat₀ : Fin s × (Fin k × Fin p) → ℝ)
    {C₁ C₂ L_M : ℝ}
    (hMhat : ∀ u : Fin s × (Fin k × Fin p) → ℝ,
      Mhat u = fun (r, i) ↦ M_mac (fun l ↦ (stageBlockProj s k p *ᵥ u) (r, l)) i)
    (hPM : ∀ ρ : Fin p → ℝ, blockProj k p *ᵥ M_mac ρ = ρ)
    (hL_M0 : 0 ≤ L_M) (hM_lip : ∀ ρ₁ ρ₂ : Fin p → ℝ, ‖M_mac ρ₁ - M_mac ρ₂‖ ≤ L_M * ‖ρ₁ - ρ₂‖)
    (hdet : IsUnit (1 + stageCoeffMat T dt k p *
      stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r))).det)
    (hC₁ : ∀ w : Fin s × (Fin k × Fin p) → ℝ,
      ‖(1 + stageCoeffMat T dt k p *
        stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r)))⁻¹ *ᵥ w‖ ≤ C₁ * ‖w‖)
    (hC₂ : ∀ w : Fin s × (Fin k × Fin p) → ℝ,
      ‖((1 + stageCoeffMat T dt k p *
        stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r)))⁻¹ *
          (stageCoeffMat T dt k p *
            stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r)))) *ᵥ w‖ ≤ C₂ * ‖w‖)
    (hpos : 0 < C₁ + C₂ * L_M * (k : ℝ)) (u v : Fin s × (Fin k × Fin p) → ℝ) :
    (C₁ + C₂ * L_M * (k : ℝ))⁻¹ * ‖u - v‖ ≤
      ‖decL1 (stageCoeffMat T dt k p) Chat Λhat
          (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r))) δx Mhat Fhat₀ u -
        decL1 (stageCoeffMat T dt k p) Chat Λhat
          (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r))) δx Mhat Fhat₀ v‖ := by
  by_cases hne : Nonempty (Fin s × (Fin k × Fin p))
  · obtain ⟨x₀⟩ := hne
    have hC2_0 : 0 ≤ C₂ := by
      simpa [Pi.norm_single] using (norm_nonneg _).trans (hC₂ (Pi.single x₀ 1))
    let Ahat := stageCoeffMat T dt k p
    let Ωhat := stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ωtilde r))
    let w := decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ u - decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ v
    have hP0 : ∀ z, stageBlockProj s k p *ᵥ (Ahat *ᵥ (Ωhat *ᵥ (Mhat z - z))) = 0 := fun z ↦
      stageBlockProj_mulVec_stageCoeffMat_collision T dt Ωtilde fun r ↦ by
        rw [show (fun i ↦ Mhat z (r, i)) = M_mac (fun l ↦ (stageBlockProj s k p *ᵥ z) (r, l))
          from funext fun i ↦ congr_fun (hMhat z) (r, i), hPM]
        ext l; exact stageBlockProj_mulVec z r l
    have hw_eq1 : w = (u - v) -
        (Ahat *ᵥ (Ωhat *ᵥ (Mhat u - u)) - Ahat *ᵥ (Ωhat *ᵥ (Mhat v - v))) := by
      dsimp only [w]; rw [decL1_def, decL1_def]; abel
    have hPw : stageBlockProj s k p *ᵥ w = stageBlockProj s k p *ᵥ (u - v) := by
      rw [hw_eq1, Matrix.mulVec_sub (stageBlockProj s k p),
        Matrix.mulVec_sub (stageBlockProj s k p) (Ahat *ᵥ _), hP0 u, hP0 v, sub_zero, sub_zero]
    have hM_norm : ‖Mhat u - Mhat v‖ ≤ L_M * (k : ℝ) * ‖w‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; rintro ⟨r, i⟩
      let ρu : Fin p → ℝ := fun l ↦ (stageBlockProj s k p *ᵥ u) (r, l)
      let ρv : Fin p → ℝ := fun l ↦ (stageBlockProj s k p *ᵥ v) (r, l)
      have hρ : ‖ρu - ρv‖ ≤ (k : ℝ) * ‖w‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro l
        have hdl : (ρu - ρv) l = (stageBlockProj s k p *ᵥ w) (r, l) := by
          change (stageBlockProj s k p *ᵥ u) (r, l) - (stageBlockProj s k p *ᵥ v) (r, l) = _
          rw [hPw, Matrix.mulVec_sub, Pi.sub_apply]
        rw [Real.norm_eq_abs, hdl, stageBlockProj_mulVec, blockProj_mulVec]
        calc |∑ q : Fin k, w (r, (q, l))|
            ≤ ∑ q : Fin k, |w (r, (q, l))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q : Fin k, ‖w‖ := Finset.sum_le_sum fun q _ ↦ by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm w (r, (q, l))
          _ = (k : ℝ) * ‖w‖ := by simp
      rw [Real.norm_eq_abs, show (Mhat u - Mhat v) (r, i) = (M_mac ρu - M_mac ρv) i by
        rw [Pi.sub_apply, hMhat u, hMhat v]; rfl]
      refine le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M_mac ρu - M_mac ρv) i)
        ((hM_lip ρu ρv).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hρ hL_M0))
    have hw_eq2 : (1 + Ahat * Ωhat) *ᵥ (u - v) = w + (Ahat * Ωhat) *ᵥ (Mhat u - Mhat v) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hw_eq1]
      simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
    have huv_eq : u - v = (1 + Ahat * Ωhat)⁻¹ *ᵥ w +
        ((1 + Ahat * Ωhat)⁻¹ * (Ahat * Ωhat)) *ᵥ (Mhat u - Mhat v) := by
      have hmul := congrArg ((1 + Ahat * Ωhat)⁻¹ *ᵥ ·) hw_eq2
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec] at hmul
    have huv_le : ‖u - v‖ ≤ (C₁ + C₂ * L_M * (k : ℝ)) * ‖w‖ := by
      have htri := norm_add_le ((1 + Ahat * Ωhat)⁻¹ *ᵥ w)
        (((1 + Ahat * Ωhat)⁻¹ * (Ahat * Ωhat)) *ᵥ (Mhat u - Mhat v))
      rw [← huv_eq] at htri
      linarith [hC₁ w, (hC₂ (Mhat u - Mhat v)).trans (mul_le_mul_of_nonneg_left hM_norm hC2_0)]
    calc (C₁ + C₂ * L_M * (k : ℝ))⁻¹ * ‖u - v‖
        ≤ (C₁ + C₂ * L_M * (k : ℝ))⁻¹ * ((C₁ + C₂ * L_M * (k : ℝ)) * ‖w‖) :=
          mul_le_mul_of_nonneg_left huv_le (inv_pos.mpr hpos).le
      _ = ‖w‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · simp [show u = v from funext fun x ↦ False.elim (hne ⟨x⟩)]

/-- **DeC iteration convergence `‖F^{(m)} - F*‖ = O(|Δt|^m)`** (`main6.tex`, Sec. 4.1, L634). -/
theorem dec_iter_sub_le_pow {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ)
    (Chat Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ) (a : Fin k → ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fstar : Fin s × (Fin k × Fin p) → ℝ) (Fseq : ℕ → Fin s × (Fin k × Fin p) → ℝ)
    {a_max L_δ γ₁ : ℝ} (ha0 : 0 ≤ a_max) (ha : ∀ q : Fin k, |a q| ≤ a_max) (hL0 : 0 ≤ L_δ)
    (hδ : ∀ u v : Fin s × (Fin k × Fin p) → ℝ, ‖δx u - δx v‖ ≤ L_δ * ‖u - v‖) (hγ₁ : 0 < γ₁)
    (hL₁ : ∀ u v : Fin s × (Fin k × Fin p) → ℝ, γ₁ * ‖u - v‖ ≤
      ‖decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ u -
        decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ v‖)
    (hstar : decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀ Fstar = 0)
    (hiter : DeferredCorrection.IsIteration
      (decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀)
      (decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀) Fseq) (m : ℕ) :
    ‖Fseq m - Fstar‖ ≤ ((T.rowSumNorm * a_max * L_δ / γ₁) * |dt|) ^ m * ‖Fseq 0 - Fstar‖ := by
  simpa [pow_one] using DeferredCorrection.norm_iter_sub_le_pow (p := 1) hγ₁
    (mul_nonneg (mul_nonneg T.rowSumNorm_nonneg ha0) hL0) (abs_nonneg dt) hL₁
    (fun u v ↦ by simpa [pow_one, mul_assoc] using
      decL1_sub_decL2_lipschitz T dt Chat Ωhat a δx Mhat Fhat₀ ha0 ha hL0 hδ u v) hstar hiter m

/-- **DeC accuracy order `O(|Δt|^{\min(q, M)})`** (`main6.tex`, Sec. 4.1, L740) against `Fexact`. -/
theorem dec_iter_sub_exact_min_le {s k p : ℕ} (T : ButcherTableau s) {dt : ℝ} (hdt : |dt| ≤ 1)
    (Chat Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ) (a : Fin k → ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fstar Fexact : Fin s × (Fin k × Fin p) → ℝ)
    (Fseq : ℕ → Fin s × (Fin k × Fin p) → ℝ) {a_max L_δ γ₁ C_L2 C_0 : ℝ} {q M : ℕ}
    (ha0 : 0 ≤ a_max) (ha : ∀ r : Fin k, |a r| ≤ a_max) (hL0 : 0 ≤ L_δ)
    (hδ : ∀ u v : Fin s × (Fin k × Fin p) → ℝ, ‖δx u - δx v‖ ≤ L_δ * ‖u - v‖) (hγ₁ : 0 < γ₁)
    (hL₁ : ∀ u v : Fin s × (Fin k × Fin p) → ℝ, γ₁ * ‖u - v‖ ≤
      ‖decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ u -
        decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ v‖)
    (hstar : decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀ Fstar = 0)
    (hiter : DeferredCorrection.IsIteration
      (decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀)
      (decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀) Fseq)
    (hC_L2 : 0 ≤ C_L2) (hL2 : ‖Fstar - Fexact‖ ≤ C_L2 * |dt| ^ q)
    (hC_0 : 0 ≤ C_0) (h0 : ‖Fseq 0 - Fstar‖ ≤ C_0) : ‖Fseq M - Fexact‖ ≤
      (C_L2 + (T.rowSumNorm * a_max * L_δ / γ₁) ^ M * C_0) * |dt| ^ (min q M) :=
  DeferredCorrection.norm_iter_sub_exact_min_le (abs_nonneg dt) hdt hC_L2 hC_0
    (div_nonneg (mul_nonneg (mul_nonneg T.rowSumNorm_nonneg ha0) hL0) hγ₁.le) hL2 h0
    (dec_iter_sub_le_pow T dt Chat Ωhat a δx Mhat Fhat₀ Fstar Fseq ha0 ha hL0 hδ hγ₁ hL₁ hstar
      hiter M)

/-- **Local-error DeC accuracy `O(|Δt|^{\min(q, M) + 1})`** (`main6.tex`, Sec. 4.1). -/
theorem dec_iter_sub_exact_succ_min_le {s k p : ℕ} (T : ButcherTableau s) {dt : ℝ} (hdt : |dt| ≤ 1)
    (Chat Ωhat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ) (a : Fin k → ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fstar Fexact : Fin s × (Fin k × Fin p) → ℝ)
    (Fseq : ℕ → Fin s × (Fin k × Fin p) → ℝ) {a_max L_δ γ₁ C_L2 C_0 : ℝ} {q M : ℕ}
    (ha0 : 0 ≤ a_max) (ha : ∀ r : Fin k, |a r| ≤ a_max) (hL0 : 0 ≤ L_δ)
    (hδ : ∀ u v : Fin s × (Fin k × Fin p) → ℝ, ‖δx u - δx v‖ ≤ L_δ * ‖u - v‖) (hγ₁ : 0 < γ₁)
    (hL₁ : ∀ u v : Fin s × (Fin k × Fin p) → ℝ, γ₁ * ‖u - v‖ ≤
      ‖decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ u -
        decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀ v‖)
    (hstar : decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀ Fstar = 0)
    (hiter : DeferredCorrection.IsIteration
      (decL1 (stageCoeffMat T dt k p) Chat (stageVelMat s a p) Ωhat δx Mhat Fhat₀)
      (decL2 (stageCoeffMat T dt k p) (stageVelMat s a p) Ωhat δx Mhat Fhat₀) Fseq)
    (hC_L2 : 0 ≤ C_L2) (hL2 : ‖Fstar - Fexact‖ ≤ C_L2 * |dt| ^ (q + 1))
    (hC_0 : 0 ≤ C_0) (h0 : ‖Fseq 0 - Fstar‖ ≤ C_0 * |dt|) : ‖Fseq M - Fexact‖ ≤
      (C_L2 + (T.rowSumNorm * a_max * L_δ / γ₁) ^ M * C_0) * |dt| ^ (min q M + 1) :=
  DeferredCorrection.norm_iter_sub_exact_succ_min_le (abs_nonneg dt) hdt hC_L2 hC_0
    (div_nonneg (mul_nonneg (mul_nonneg T.rowSumNorm_nonneg ha0) hL0) hγ₁.le) hL2 h0
    (dec_iter_sub_le_pow T dt Chat Ωhat a δx Mhat Fhat₀ Fstar Fseq ha0 ha hL0 hδ hγ₁ hL₁ hstar
      hiter M)

/-- Equivalence between `ℒ²(F̂) = 0` and `ButcherTableau.IsStageSolution` for the semi-discrete
kinetic RHS. -/
theorem decL2_eq_zero_iff_isStageSolution {s k p : ℕ} (T : ButcherTableau s) (dt : ℝ)
    (a : Fin k → ℝ) (Ωstage : (Fin k × Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (δx0 M0 : (Fin k × Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (F₀ : Fin k × Fin p → ℝ) (Fhat : Fin s × (Fin k × Fin p) → ℝ) :
    let F_stages : Fin s → (Fin k × Fin p → ℝ) := fun r i ↦ Fhat (r, i)
    let rhs : (Fin k × Fin p → ℝ) → (Fin k × Fin p → ℝ) :=
      fun F ↦ -(kineticVelMatrix a p *ᵥ δx0 F) + Ωstage F *ᵥ (M0 F - F)
    decL2 (stageCoeffMat T dt k p) (stageVelMat s a p)
        (stageBlockDiag (fun r ↦ Ωstage (F_stages r)))
        (fun G (r, i) ↦ δx0 (fun j ↦ G (r, j)) i)
        (fun G (r, i) ↦ M0 (fun j ↦ G (r, j)) i)
        (Function.uncurry (fun _ : Fin s ↦ F₀)) Fhat = 0 ↔
      T.IsStageSolution rhs dt F₀ F_stages := by
  intro F_stages rhs
  rw [decL2_def, sub_eq_zero, ButcherTableau.isStageSolution_iff_forall, funext_iff, Prod.forall]
  refine forall_congr' fun r ↦ ?_; rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Function.uncurry_apply_pair, stageCoeffMat_mulVec,
    stageVelMat_mulVec, stageBlockDiag_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    rhs, Pi.neg_apply]
  simp_rw [show ∀ x : Fin s, (fun j ↦ δx0 (fun l ↦ Fhat (x, l)) j) = δx0 (F_stages x) from
      fun _ ↦ rfl,
    show ∀ x : Fin s, (fun j ↦ M0 (fun l ↦ Fhat (x, l)) j - Fhat (x, j)) =
      M0 (F_stages x) - F_stages x from fun _ ↦ rfl,
    mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  change (F_stages r i - F₀ i + _ = _) ↔ _; constructor <;> intro h <;> linarith

/-- **Stiffly accurate RK readout reduction** (`main6.tex`, Eq. `(eq:RK_simplified_update)`):
for a stiffly accurate `(s + 1)`-stage tableau solving `ℒ²(F̂) = 0`, `T.stageOut` equals `F_s`. -/
theorem stageOut_eq_last_of_decL2_eq_zero {s k p : ℕ} {T : ButcherTableau (s + 1)} (dt : ℝ)
    (a : Fin k → ℝ) (Ωstage : (Fin k × Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (δx0 M0 : (Fin k × Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (F₀ : Fin k × Fin p → ℝ) (Fhat : Fin (s + 1) × (Fin k × Fin p) → ℝ)
    (hSA : T.IsStifflyAccurate)
    (hL2 : decL2 (stageCoeffMat T dt k p) (stageVelMat (s + 1) a p)
        (stageBlockDiag (fun r ↦ Ωstage (fun i ↦ Fhat (r, i))))
        (fun G (r, i) ↦ δx0 (fun j ↦ G (r, j)) i)
        (fun G (r, i) ↦ M0 (fun j ↦ G (r, j)) i)
        (Function.uncurry (fun _ : Fin (s + 1) ↦ F₀)) Fhat = 0) :
    T.stageOut (fun F ↦ -(kineticVelMatrix a p *ᵥ δx0 F) + Ωstage F *ᵥ (M0 F - F))
      dt F₀ (fun r i ↦ Fhat (r, i)) = fun i ↦ Fhat (Fin.last s, i) :=
  T.stageOut_eq_last_of_isStageSolution hSA
    ((decL2_eq_zero_iff_isStageSolution T dt a Ωstage δx0 M0 F₀ Fhat).mp hL2)

/-- **Explicit DeC matrix inversion in the source order** (`main6.tex`, Eq. `(eq:DeC_explicit)`):
valid for `T̂ = Ω̂⁻¹` without assuming `T̂` commutes with `Â`. -/
theorem dec_explicit_paper_of_isUnit {s k p : ℕ}
    {Ahat Ωhat That : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ}
    {b₀ Fnext Mnext : Fin s × (Fin k × Fin p) → ℝ}
    (hΩ : IsUnit Ωhat.det) (hThat : That = Ωhat⁻¹) (hsum : IsUnit (That + Ahat).det) :
    (1 + Ahat * Ωhat) *ᵥ Fnext = b₀ + (Ahat * Ωhat) *ᵥ Mnext ↔
      Fnext = That *ᵥ ((That + Ahat)⁻¹ *ᵥ b₀) + Ahat *ᵥ ((That + Ahat)⁻¹ *ᵥ Mnext) := by
  have hfac1 : (1 + Ahat * Ωhat) * That = That + Ahat := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hThat,
      Matrix.mul_nonsing_inv _ hΩ, Matrix.mul_one]
  have hfac2 : (1 + Ahat * Ωhat) * Ahat = Ahat * Ωhat * (That + Ahat) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc Ahat Ωhat That,
      hThat, Matrix.mul_nonsing_inv _ hΩ, Matrix.mul_one]
  have h1A : IsUnit (1 + Ahat * Ωhat).det := by
    rw [show 1 + Ahat * Ωhat = (That + Ahat) * Ωhat by
      rw [Matrix.add_mul, hThat, Matrix.nonsing_inv_mul _ hΩ], Matrix.det_mul]
    exact hsum.mul hΩ
  have happly : (1 + Ahat * Ωhat) *ᵥ
      (That *ᵥ ((That + Ahat)⁻¹ *ᵥ b₀) + Ahat *ᵥ ((That + Ahat)⁻¹ *ᵥ Mnext)) =
      b₀ + (Ahat * Ωhat) *ᵥ Mnext := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hfac1, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hsum, Matrix.one_mulVec, Matrix.mulVec_mulVec, hfac2,
      Matrix.mulVec_mulVec, Matrix.mul_assoc (Ahat * Ωhat), Matrix.mul_nonsing_inv _ hsum,
      Matrix.mul_one]
  exact ⟨fun h ↦ by have hm := congrArg ((1 + Ahat * Ωhat)⁻¹ *ᵥ ·) (h.trans happly.symm)
                    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h1A, Matrix.one_mulVec,
                      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h1A, Matrix.one_mulVec] at hm,
    fun h ↦ by rw [h, happly]⟩

/-- **Direct explicit DeC inversion formulated via `T̂` (`(T̂ + Â) Fnext = T̂ b₀ + Â Mnext`)**:
valid without assuming `T̂` is invertible or commutes with `Â`. -/
theorem dec_solve_via_inv {s k p : ℕ}
    {Ahat That : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ}
    {b₀ Fnext Mnext : Fin s × (Fin k × Fin p) → ℝ}
    (hsum : IsUnit (That + Ahat).det) :
    (That + Ahat) *ᵥ Fnext = That *ᵥ b₀ + Ahat *ᵥ Mnext ↔
      Fnext = (That + Ahat)⁻¹ *ᵥ (That *ᵥ b₀ + Ahat *ᵥ Mnext) :=
  ⟨fun h ↦ by have hm := congrArg ((That + Ahat)⁻¹ *ᵥ ·) h
              rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hsum, Matrix.one_mulVec] at hm,
   fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hsum, Matrix.one_mulVec]⟩

/-- Agreement of the two explicit DeC inversion formulas when `T̂` and `Â` commute. -/
theorem dec_explicit_paper_eq_solve_of_commute {s k p : ℕ}
    {Ahat That : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ}
    (b₀ Mnext : Fin s × (Fin k × Fin p) → ℝ)
    (hcomm : Commute That Ahat) (hsum : IsUnit (That + Ahat).det) :
    That *ᵥ ((That + Ahat)⁻¹ *ᵥ b₀) + Ahat *ᵥ ((That + Ahat)⁻¹ *ᵥ Mnext) =
      (That + Ahat)⁻¹ *ᵥ (That *ᵥ b₀ + Ahat *ᵥ Mnext) := by
  have hinv_c : ∀ M : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ,
      Commute (That + Ahat) M → M * (That + Ahat)⁻¹ = (That + Ahat)⁻¹ * M := fun M hM ↦ by
    have h1 : (That + Ahat) * (M * (That + Ahat)⁻¹) = M := by
      rw [← Matrix.mul_assoc, hM.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hsum,
        Matrix.mul_one]
    have h2 := congrArg ((That + Ahat)⁻¹ * ·) h1
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsum, Matrix.one_mul] at h2
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv_c That (Commute.add_left (.refl _) hcomm.symm),
    ← Matrix.mulVec_mulVec]; congr 1
  rw [Matrix.mulVec_mulVec, hinv_c Ahat (Commute.add_left hcomm (.refl _)), ← Matrix.mulVec_mulVec]

/-- Inviscid limit `T̂ = 0` of the explicit DeC update yields `Fnext = Mnext` when
`IsUnit Â.det`. -/
theorem dec_inviscid_limit {s k p : ℕ}
    {Ahat : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ}
    (b₀ Mnext : Fin s × (Fin k × Fin p) → ℝ) (hA : IsUnit Ahat.det) :
    (0 : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ) *ᵥ
          (((0 : Matrix _ _ ℝ) + Ahat)⁻¹ *ᵥ b₀) +
        Ahat *ᵥ (((0 : Matrix _ _ ℝ) + Ahat)⁻¹ *ᵥ Mnext) = Mnext ∧
      ((0 : Matrix _ _ ℝ) + Ahat)⁻¹ *ᵥ
          ((0 : Matrix _ _ ℝ) *ᵥ b₀ + Ahat *ᵥ Mnext) = Mnext :=
  ⟨by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA],
   by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA]⟩

/-- **Lobatto IIIA singularity on Navier–Stokes-like `T̂`** (`main6.tex`, Sec. 4.1.2):
if row `0` of `T.matrix` vanishes and row `(0, (0, 0))` of `T̂` vanishes,
then `(T̂ + Â).det = 0`. -/
theorem lobattoIIIA_add_stageCoeffMat_det_zero {s k p : ℕ}
    [NeZero s] [NeZero k] [NeZero p] {T : ButcherTableau s} {dt : ℝ}
    {That : Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ}
    (hT : ∀ j : Fin s, T.matrix 0 j = 0)
    (hThat : ∀ col : Fin s × (Fin k × Fin p), That (0, (0, 0)) col = 0) :
    (That + stageCoeffMat T dt k p).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (0, (0, 0)) fun col ↦ ?_
  simp [stageCoeffMat_def, Matrix.kroneckerMap_apply, hThat col, hT col.1]

/-- Specialization of `lobattoIIIA_add_stageCoeffMat_det_zero` to `lobattoIIIA2`. -/
theorem lobattoIIIA2_add_stageCoeffMat_det_zero {k p : ℕ} [NeZero k] [NeZero p] (dt : ℝ)
    {That : Matrix (Fin 2 × (Fin k × Fin p)) (Fin 2 × (Fin k × Fin p)) ℝ}
    (hThat : ∀ col : Fin 2 × (Fin k × Fin p), That (0, (0, 0)) col = 0) :
    (That + stageCoeffMat lobattoIIIA2 dt k p).det = 0 :=
  lobattoIIIA_add_stageCoeffMat_det_zero (fun j ↦ by fin_cases j <;> simp) hThat

/-- Specialization of `lobattoIIIA_add_stageCoeffMat_det_zero` to `lobattoIIIA4`. -/
theorem lobattoIIIA4_add_stageCoeffMat_det_zero {k p : ℕ} [NeZero k] [NeZero p] (dt : ℝ)
    {That : Matrix (Fin 3 × (Fin k × Fin p)) (Fin 3 × (Fin k × Fin p)) ℝ}
    (hThat : ∀ col : Fin 3 × (Fin k × Fin p), That (0, (0, 0)) col = 0) :
    (That + stageCoeffMat lobattoIIIA4 dt k p).det = 0 :=
  lobattoIIIA_add_stageCoeffMat_det_zero lobattoIIIA4_matrix_0 hThat

open scoped MatrixOrder in
private lemma posSemidef_mulVec_eq_zero_of_dotProduct {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) {v : Fin p → ℝ} (hv : dotProduct v (B *ᵥ v) = 0) : B *ᵥ v = 0 := by
  let K : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt B
  have hK_sq : K * K = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hK_T : Kᵀ = K := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian.eq
  have hKv : dotProduct (K *ᵥ v) (K *ᵥ v) = 0 := by
    nth_rw 1 [← Matrix.vecMul_transpose K v]
    rw [← Matrix.dotProduct_mulVec, hK_T, Matrix.mulVec_mulVec, hK_sq, hv]
  rw [← hK_sq, ← Matrix.mulVec_mulVec, dotProduct_self_eq_zero.mp hKv, Matrix.mulVec_zero]

open scoped MatrixOrder in
/-- **Stagewise `(T̂ + Â)` invertibility for singular positive-semidefinite `Ttilde`**
(`main6.tex`, Sec. 4.1.2): if `T.matrix` is invertible, `0 < T.weights r`,
`(diag(b) * A + Aᵀ * diag(b)).PosSemidef`, `0 < dt`, `S.PosDef`, and `(S * Ttilde r).PosSemidef`,
then `T̂ + Â` is invertible even when each `Ttilde r` is singular. -/
theorem stageBlockDiag_add_stageCoeffMat_isUnit_of_posDef_symm {s k p : ℕ}
    {T : ButcherTableau s} {dt : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    {Ttilde : Fin s → Matrix (Fin p) (Fin p) ℝ}
    (hA_det : IsUnit T.matrix.det) (hb_pos : ∀ r : Fin s, 0 < T.weights r)
    (hM_psd : (Matrix.diagonal T.weights * T.matrix +
      T.matrixᵀ * Matrix.diagonal T.weights).PosSemidef)
    (hdt : 0 < dt) (hS : S.PosDef) (hST : ∀ r : Fin s, (S * Ttilde r).PosSemidef) :
    IsUnit (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ttilde r)) +
      stageCoeffMat T dt k p).det := by
  rw [isUnit_iff_ne_zero]; intro hdet0
  obtain ⟨x, hx_ne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let That := stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ttilde r))
  let Ahat := stageCoeffMat T dt k p
  let xb : Fin s → Fin k → Fin p → ℝ := fun r q l ↦ x (r, (q, l))
  have hThat_blk : ∀ r q l, (That *ᵥ x) (r, (q, l)) = (Ttilde r *ᵥ xb r q) l := fun r q l ↦ by
    dsimp only [That]; rw [stageBlockDiag_mulVec]
    simp only [Matrix.mulVec, dotProduct, blockCollisionMatrix_apply, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single q (fun _ _ hq' ↦ by simp [hq'.symm])
      (fun h ↦ absurd (Finset.mem_univ q) h)]
    simp [xb]
  have hblk_eq : ∀ r q,
      (S * Ttilde r) *ᵥ xb r q + dt • ∑ r' : Fin s, T.matrix r r' • (S *ᵥ xb r' q) = 0 := by
    intro r q
    have h0 : Ttilde r *ᵥ xb r q + dt • ∑ r' : Fin s, T.matrix r r' • xb r' q = 0 := by
      ext l; have hxl := congr_fun hx (r, (q, l))
      rw [Matrix.add_mulVec, Pi.add_apply, hThat_blk, stageCoeffMat_mulVec] at hxl
      simpa [xb, Finset.sum_apply, Finset.mul_sum, mul_assoc] using hxl
    simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sum] using
      congrArg (S *ᵥ ·) h0
  let QT : ℝ := ∑ r : Fin s, ∑ q : Fin k, T.weights r * (xb r q ⬝ᵥ (S * Ttilde r) *ᵥ xb r q)
  let QA : ℝ := ∑ q : Fin k, ∑ r : Fin s, ∑ r' : Fin s,
    (T.weights r * T.matrix r r') * (xb r q ⬝ᵥ S *ᵥ xb r' q)
  have hsum0 : QT + dt * QA = 0 := by
    have h1 : QT + dt * QA = ∑ r : Fin s, ∑ q : Fin k,
        (T.weights r * (xb r q ⬝ᵥ (S * Ttilde r) *ᵥ xb r q) +
          ∑ r' : Fin s, T.weights r * (dt * (T.matrix r r' * (xb r q ⬝ᵥ S *ᵥ xb r' q)))) := by
      dsimp only [QT, QA]
      have hdtQA : dt * ∑ q : Fin k, ∑ r : Fin s, ∑ r' : Fin s,
          (T.weights r * T.matrix r r') * (xb r q ⬝ᵥ S *ᵥ xb r' q) =
          ∑ r : Fin s, ∑ q : Fin k, ∑ r' : Fin s,
            T.weights r * (dt * (T.matrix r r' * (xb r q ⬝ᵥ S *ᵥ xb r' q))) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦
          Finset.sum_congr rfl fun r' _ ↦ by ring
      rw [hdtQA, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_add_distrib]
    rw [h1]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hd := congrArg (fun v ↦ T.weights r * dotProduct (xb r q) v) (hblk_eq r q)
    simpa [dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul, mul_add,
      Finset.mul_sum] using hd
  have hQT_term : ∀ r q, 0 ≤ T.weights r * (xb r q ⬝ᵥ (S * Ttilde r) *ᵥ xb r q) :=
    fun r q ↦ mul_nonneg (hb_pos r).le (by simpa using (hST r).dotProduct_mulVec_nonneg (xb r q))
  have hQT_nonneg : 0 ≤ QT := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun q _ ↦ hQT_term r q
  let R : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_T : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hQA_nonneg : 0 ≤ QA := Finset.sum_nonneg fun q _ ↦ by
    let w : Fin s → EuclideanSpace ℝ (Fin p) := fun r ↦ WithLp.toLp 2 (R *ᵥ xb r q)
    have hinn : ∀ r r', @inner ℝ (EuclideanSpace ℝ (Fin p)) _ (w r) (w r') =
        xb r q ⬝ᵥ S *ᵥ xb r' q := fun r r' ↦ by
      simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_congr rfl (fun l _ ↦ mul_comm _ _)]
      change (R *ᵥ xb r q) ⬝ᵥ (R *ᵥ xb r' q) = _
      nth_rw 1 [← Matrix.vecMul_transpose R (xb r q)]
      rw [← Matrix.dotProduct_mulVec, hR_T, Matrix.mulVec_mulVec, hR_sq]
    have hpsd := hM_psd.sum_inner_nonneg w
    have h2 : 2 * ∑ r : Fin s, ∑ r' : Fin s,
          (T.weights r * T.matrix r r') * @inner ℝ (EuclideanSpace ℝ (Fin p)) _ (w r) (w r') =
        ∑ r : Fin s, ∑ r' : Fin s,
          (Matrix.diagonal T.weights * T.matrix + T.matrixᵀ * Matrix.diagonal T.weights) r r' *
            @inner ℝ (EuclideanSpace ℝ (Fin p)) _ (w r) (w r') := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_eq', add_mul, Finset.sum_add_distrib]
      have hswap : (∑ r : Fin s, ∑ r' : Fin s,
            T.matrix r' r * T.weights r' * @inner ℝ (EuclideanSpace ℝ (Fin p)) _ (w r) (w r')) =
          ∑ r : Fin s, ∑ r' : Fin s,
            T.weights r * T.matrix r r' * @inner ℝ (EuclideanSpace ℝ (Fin p)) _ (w r) (w r') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ by
          rw [real_inner_comm (w r') (w r)]; ring
      rw [hswap, ← two_mul]
    simp_rw [← hinn]; linarith
  have hQT_zero : QT = 0 := by nlinarith
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hThat_x : That *ᵥ x = 0 := by
    ext ⟨r, q, l⟩; rw [hThat_blk]
    have hrq : T.weights r * (xb r q ⬝ᵥ (S * Ttilde r) *ᵥ xb r q) = 0 := by
      have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        Finset.sum_nonneg fun q _ ↦ hQT_term r q).mp hQT_zero r (Finset.mem_univ r)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hQT_term r q).mp hr q (Finset.mem_univ q)
    have hmul := congrArg (S⁻¹ *ᵥ ·) (posSemidef_mulVec_eq_zero_of_dotProduct (hST r)
      ((mul_eq_zero.mp hrq).resolve_left (hb_pos r).ne'))
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det,
      Matrix.one_mul, Matrix.mulVec_zero] at hmul
    simp [hmul]
  have hAhat_x : Ahat *ᵥ x = 0 := by rw [Matrix.add_mulVec, hThat_x, zero_add] at hx; exact hx
  have hL : (dt⁻¹ • (T.matrix⁻¹ ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ))) * Ahat = 1 := by
    dsimp only [Ahat]; rw [stageCoeffMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hdt.ne', one_smul, ← Matrix.mul_kronecker_mul,
      Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mul, Matrix.one_kronecker_one]
  exact hx_ne <| by
    simpa [Matrix.mulVec_mulVec, hL] using congrArg
      ((dt⁻¹ • (T.matrix⁻¹ ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ))) *ᵥ ·) hAhat_x

/-- **Frozen-stage `(T̂ + Â)` invertibility for real-diagonalizable `Ttilde`**
(`main6.tex`, Sec. 4.1.2): if `Ttilde = Q * diagonal d * Q⁻¹` with `0 ≤ d i`, then
`S = (Q⁻¹)ᵀ * Q⁻¹` is positive definite and `(S * Ttilde).PosSemidef`. -/
theorem stageBlockDiag_add_stageCoeffMat_isUnit_of_diag_nonneg {s k p : ℕ}
    {T : ButcherTableau s} {dt : ℝ} {Ttilde : Matrix (Fin p) (Fin p) ℝ}
    (hA_det : IsUnit T.matrix.det) (hb_pos : ∀ r : Fin s, 0 < T.weights r)
    (hM_psd : (Matrix.diagonal T.weights * T.matrix +
      T.matrixᵀ * Matrix.diagonal T.weights).PosSemidef)
    (hdt : 0 < dt) {Q : (Matrix (Fin p) (Fin p) ℝ)ˣ} {d : Fin p → ℝ}
    (hd : ∀ i : Fin p, 0 ≤ d i) (hT : Ttilde = Q * Matrix.diagonal d * Q⁻¹) :
    IsUnit (stageBlockDiag (fun _ ↦ blockCollisionMatrix k Ttilde) +
      stageCoeffMat T dt k p).det := by
  let Qi : Matrix (Fin p) (Fin p) ℝ := ↑Q⁻¹
  have hS : (Qiᵀ * Qi).PosDef := by
    simpa [Qi, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff (Q⁻¹).isUnit
        (x := (1 : Matrix (Fin p) (Fin p) ℝ))).mpr Matrix.PosDef.one
  have hST : ((Qiᵀ * Qi) * Ttilde).PosSemidef := by
    have hQQ : Qi * (Q : Matrix (Fin p) (Fin p) ℝ) = 1 := by
      dsimp only [Qi]; rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hT, show (Qiᵀ * Qi) * (↑Q * Matrix.diagonal d * Qi) = Qiᵀ * Matrix.diagonal d * Qi by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qi (Q : Matrix (Fin p) (Fin p) ℝ), hQQ,
        Matrix.one_mul]]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_diagonal_iff.mpr hd).conjTranspose_mul_mul_same Qi
  exact stageBlockDiag_add_stageCoeffMat_isUnit_of_posDef_symm
    hA_det hb_pos hM_psd hdt hS (fun _ ↦ hST)

end HighOrderDeC

/-! ### Section 4.1.3: Properties of Lobatto IIIC and Lobatto IIIA Tableaus -/

section LobattoProperties

/-- `lobattoIIIC2` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem lobattoIIIC2_isNodeConsistent : lobattoIIIC2.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
/-- `lobattoIIIC2` is stiffly accurate (`a_{1, j} = b_j`). -/
theorem lobattoIIIC2_isStifflyAccurate : lobattoIIIC2.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro j; fin_cases j <;> rfl
/-- Exact determinant `det(A) = 1 / 2` of `lobattoIIIC2.matrix`. -/
theorem lobattoIIIC2_matrix_det : lobattoIIIC2.matrix.det = 1 / 2 := by
  rw [Matrix.det_fin_two]; norm_num
/-- `lobattoIIIC2.matrix` is invertible (`IsUnit det`). -/
theorem lobattoIIIC2_isUnit_matrix_det : IsUnit lobattoIIIC2.matrix.det := by
  rw [lobattoIIIC2_matrix_det]; norm_num
/-- `lobattoIIIC2` satisfies quadrature order $B(2)$. -/
theorem lobattoIIIC2_hasQuadratureOrder : lobattoIIIC2.HasQuadratureOrder 2 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk2; interval_cases k <;> norm_num [Fin.sum_univ_two]
/-- `lobattoIIIC2` satisfies stage order $C(1)$. -/
theorem lobattoIIIC2_hasStageOrder : lobattoIIIC2.HasStageOrder 1 := by
  rw [ButcherTableau.hasStageOrder_iff]
  intro i k hk1 hk2; have hk : k = 1 := by omega
  subst hk; fin_cases i <;> norm_num [Fin.sum_univ_two]
/-- `lobattoIIIC2` satisfies classical order 2. -/
theorem lobattoIIIC2_isOrderTwo : lobattoIIIC2.IsOrderTwo :=
  lobattoIIIC2_hasQuadratureOrder.isOrderTwo le_rfl
/-- `lobattoIIIC2` satisfies classical order 1. -/
theorem lobattoIIIC2_isOrderOne : lobattoIIIC2.IsOrderOne := lobattoIIIC2_isOrderTwo.isOrderOne

/-- `lobattoIIIC4` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem lobattoIIIC4_isNodeConsistent : lobattoIIIC4.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
/-- `lobattoIIIC4` is stiffly accurate (`a_{2, j} = b_j`). -/
theorem lobattoIIIC4_isStifflyAccurate : lobattoIIIC4.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro j; fin_cases j <;> rfl
/-- Exact determinant `det(A) = 1 / 24` of `lobattoIIIC4.matrix`. -/
theorem lobattoIIIC4_matrix_det : lobattoIIIC4.matrix.det = 1 / 24 := by
  rw [Matrix.det_fin_three]; norm_num
/-- `lobattoIIIC4.matrix` is invertible (`IsUnit det`). -/
theorem lobattoIIIC4_isUnit_matrix_det : IsUnit lobattoIIIC4.matrix.det := by
  rw [lobattoIIIC4_matrix_det]; norm_num
/-- `lobattoIIIC4` satisfies quadrature order $B(4)$. -/
theorem lobattoIIIC4_hasQuadratureOrder : lobattoIIIC4.HasQuadratureOrder 4 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk4; interval_cases k <;> norm_num [Fin.sum_univ_three]
/-- `lobattoIIIC4` satisfies stage order $C(2)$. -/
theorem lobattoIIIC4_hasStageOrder : lobattoIIIC4.HasStageOrder 2 := by
  rw [ButcherTableau.hasStageOrder_iff]
  intro i k hk1 hk2; interval_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_three]
/-- `lobattoIIIC4` satisfies classical order 3. -/
theorem lobattoIIIC4_isOrderThree : lobattoIIIC4.IsOrderThree :=
  ButcherTableau.isOrderThree_of_hasStageOrder_two
    (lobattoIIIC4_hasQuadratureOrder.mono (by omega)) lobattoIIIC4_hasStageOrder
/-- `lobattoIIIC4` satisfies classical order 2. -/
theorem lobattoIIIC4_isOrderTwo : lobattoIIIC4.IsOrderTwo := lobattoIIIC4_isOrderThree.isOrderTwo
/-- `lobattoIIIC4` satisfies classical order 1. -/
theorem lobattoIIIC4_isOrderOne : lobattoIIIC4.IsOrderOne := lobattoIIIC4_isOrderTwo.isOrderOne

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt5_cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
  calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [sqrt5_sq, mul_comm]
private lemma sqrt5_pow4 : Real.sqrt 5 ^ 4 = 25 := by nlinarith [sqrt5_sq]
private lemma lobattoIIIC6_nodes_eval (i : Fin 4) :
    lobattoIIIC6.nodes i = ![0, 1 / 2 - Real.sqrt 5 / 10, 1 / 2 + Real.sqrt 5 / 10, 1] i := by
  fin_cases i <;> simp
private lemma lobattoIIIC6_entry (i j : Fin 4) :
    lobattoIIIC6.matrix i j =
      ![![1 / 12, -Real.sqrt 5 / 12, Real.sqrt 5 / 12, -1 / 12],
        ![1 / 12, 1 / 4, (10 - 7 * Real.sqrt 5) / 60, Real.sqrt 5 / 60],
        ![1 / 12, (10 + 7 * Real.sqrt 5) / 60, 1 / 4, -Real.sqrt 5 / 60],
        ![1 / 12, 5 / 12, 5 / 12, 1 / 12]] i j := by
  fin_cases i <;> fin_cases j <;> simp [lobattoIIIC6_matrix_apply]

/-- `lobattoIIIC6` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem lobattoIIIC6_isNodeConsistent : lobattoIIIC6.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i
  rw [Fin.sum_univ_four, lobattoIIIC6_nodes_eval]; simp only [lobattoIIIC6_entry]
  fin_cases i <;> (simp; ring)

/-- `lobattoIIIC6` is stiffly accurate (`a_{3, j} = b_j`). -/
theorem lobattoIIIC6_isStifflyAccurate : lobattoIIIC6.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro j; fin_cases j <;> rfl

/-- Exact determinant `det(A) = 1 / 360` of `lobattoIIIC6.matrix`. -/
theorem lobattoIIIC6_matrix_det : lobattoIIIC6.matrix.det = 1 / 360 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, lobattoIIIC6_entry]
  norm_num [sqrt5_sq]; ring_nf; simp only [sqrt5_sq]; norm_num

/-- `lobattoIIIC6.matrix` is invertible (`IsUnit det`). -/
theorem lobattoIIIC6_isUnit_matrix_det : IsUnit lobattoIIIC6.matrix.det := by
  rw [lobattoIIIC6_matrix_det]; norm_num

/-- `lobattoIIIC6` satisfies quadrature order $B(6)$. -/
theorem lobattoIIIC6_hasQuadratureOrder : lobattoIIIC6.HasQuadratureOrder 6 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]; intro k hk1 hk6
  interval_cases k <;> simp only [Fin.sum_univ_four, lobattoIIIC6_weights_0,
    lobattoIIIC6_weights_1, lobattoIIIC6_weights_2, lobattoIIIC6_weights_3, lobattoIIIC6_nodes_0,
    lobattoIIIC6_nodes_1, lobattoIIIC6_nodes_2, lobattoIIIC6_nodes_3] <;>
    ring_nf <;> simp only [sqrt5_sq, sqrt5_pow4] <;> norm_num

/-- `lobattoIIIC6` satisfies stage order $C(3)$. -/
theorem lobattoIIIC6_hasStageOrder : lobattoIIIC6.HasStageOrder 3 := by
  rw [ButcherTableau.hasStageOrder_iff]; intro i k hk1 hk3
  rw [Fin.sum_univ_four, lobattoIIIC6_nodes_eval]; simp only [lobattoIIIC6_entry]
  interval_cases k <;> fin_cases i <;> (simp; ring_nf) <;>
    (simp only [sqrt5_sq, sqrt5_cube]; ring)

/-- `lobattoIIIC6` satisfies classical order 3. -/
theorem lobattoIIIC6_isOrderThree : lobattoIIIC6.IsOrderThree :=
  ButcherTableau.isOrderThree_of_hasStageOrder_two
    (lobattoIIIC6_hasQuadratureOrder.mono (by omega)) (lobattoIIIC6_hasStageOrder.mono (by omega))
/-- `lobattoIIIC6` satisfies classical order 2. -/
theorem lobattoIIIC6_isOrderTwo : lobattoIIIC6.IsOrderTwo := lobattoIIIC6_isOrderThree.isOrderTwo
/-- `lobattoIIIC6` satisfies classical order 1. -/
theorem lobattoIIIC6_isOrderOne : lobattoIIIC6.IsOrderOne := lobattoIIIC6_isOrderTwo.isOrderOne

/-- `lobattoIIIA2` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem lobattoIIIA2_isNodeConsistent : lobattoIIIA2.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
/-- `lobattoIIIA2` is stiffly accurate (`a_{1, j} = b_j`). -/
theorem lobattoIIIA2_isStifflyAccurate : lobattoIIIA2.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro j; fin_cases j <;> rfl
/-- Row `0` of `lobattoIIIA2.matrix` vanishes identically. -/
theorem lobattoIIIA2_matrix_zero_row (j : Fin 2) : lobattoIIIA2.matrix 0 j = 0 := by
  fin_cases j <;> rfl
/-- `lobattoIIIA2.matrix` is singular (`det = 0`). -/
theorem lobattoIIIA2_matrix_det : lobattoIIIA2.matrix.det = 0 := by
  rw [Matrix.det_fin_two]; norm_num
/-- `lobattoIIIA2` satisfies quadrature order $B(2)$. -/
theorem lobattoIIIA2_hasQuadratureOrder : lobattoIIIA2.HasQuadratureOrder 2 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk2; interval_cases k <;> norm_num [Fin.sum_univ_two]
/-- `lobattoIIIA2` satisfies stage order $C(2)$. -/
theorem lobattoIIIA2_hasStageOrder : lobattoIIIA2.HasStageOrder 2 := by
  rw [ButcherTableau.hasStageOrder_iff]
  intro i k hk1 hk2; interval_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_two]
/-- `lobattoIIIA2` satisfies classical order 2. -/
theorem lobattoIIIA2_isOrderTwo : lobattoIIIA2.IsOrderTwo :=
  lobattoIIIA2_hasQuadratureOrder.isOrderTwo le_rfl
/-- `lobattoIIIA2` satisfies classical order 1. -/
theorem lobattoIIIA2_isOrderOne : lobattoIIIA2.IsOrderOne := lobattoIIIA2_isOrderTwo.isOrderOne

/-- `lobattoIIIA4` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem lobattoIIIA4_isNodeConsistent : lobattoIIIA4.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
/-- `lobattoIIIA4` is stiffly accurate (`a_{2, j} = b_j`). -/
theorem lobattoIIIA4_isStifflyAccurate : lobattoIIIA4.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro j; fin_cases j <;> rfl
/-- `lobattoIIIA4.matrix` is singular (`det = 0`). -/
theorem lobattoIIIA4_matrix_det : lobattoIIIA4.matrix.det = 0 := by
  rw [Matrix.det_fin_three]; norm_num
/-- `lobattoIIIA4` satisfies quadrature order $B(4)$. -/
theorem lobattoIIIA4_hasQuadratureOrder : lobattoIIIA4.HasQuadratureOrder 4 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk4; interval_cases k <;> norm_num [Fin.sum_univ_three]
/-- `lobattoIIIA4` satisfies stage order $C(3)$. -/
theorem lobattoIIIA4_hasStageOrder : lobattoIIIA4.HasStageOrder 3 := by
  rw [ButcherTableau.hasStageOrder_iff]
  intro i k hk1 hk3; interval_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_three]
/-- `lobattoIIIA4` satisfies classical order 3. -/
theorem lobattoIIIA4_isOrderThree : lobattoIIIA4.IsOrderThree :=
  ButcherTableau.isOrderThree_of_hasStageOrder_two
    (lobattoIIIA4_hasQuadratureOrder.mono (by omega)) (lobattoIIIA4_hasStageOrder.mono (by omega))
/-- `lobattoIIIA4` satisfies classical order 2. -/
theorem lobattoIIIA4_isOrderTwo : lobattoIIIA4.IsOrderTwo := lobattoIIIA4_isOrderThree.isOrderTwo
/-- `lobattoIIIA4` satisfies classical order 1. -/
theorem lobattoIIIA4_isOrderOne : lobattoIIIA4.IsOrderOne := lobattoIIIA4_isOrderTwo.isOrderOne

private lemma posSemidef_vecMulVec_self {m : ℕ} (v : Fin m → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have h : star x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h]; exact sq_nonneg _

/-- Positive semidefiniteness of `diag(b) A + Aᵀ diag(b) = (1/2) I₂` for `lobattoIIIC2`. -/
theorem lobattoIIIC2_diag_weights_mul_matrix_posSemidef :
    (Matrix.diagonal lobattoIIIC2.weights * lobattoIIIC2.matrix +
      lobattoIIIC2.matrixᵀ * Matrix.diagonal lobattoIIIC2.weights).PosSemidef := by
  have heq : Matrix.diagonal lobattoIIIC2.weights * lobattoIIIC2.matrix +
      lobattoIIIC2.matrixᵀ * Matrix.diagonal lobattoIIIC2.weights = (1 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]; exact Matrix.PosDef.one.posSemidef.smul (by norm_num)

/-- Positive semidefiniteness of `diag(b) A + Aᵀ diag(b)` for `lobattoIIIC4`. -/
theorem lobattoIIIC4_diag_weights_mul_matrix_posSemidef :
    (Matrix.diagonal lobattoIIIC4.weights * lobattoIIIC4.matrix +
      lobattoIIIC4.matrixᵀ * Matrix.diagonal lobattoIIIC4.weights).PosSemidef := by
  have heq : Matrix.diagonal lobattoIIIC4.weights * lobattoIIIC4.matrix +
      lobattoIIIC4.matrixᵀ * Matrix.diagonal lobattoIIIC4.weights =
      (1 / 18 : ℝ) • Matrix.vecMulVec ![1, 1, 1] ![1, 1, 1] +
        (1 / 2 : ℝ) • Matrix.vecMulVec ![0, 1, 0] ![0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three]
  rw [heq]; exact ((posSemidef_vecMulVec_self _).smul (by norm_num)).add
    ((posSemidef_vecMulVec_self _).smul (by norm_num))

/-- Positive semidefiniteness of `diag(b) A + Aᵀ diag(b)` for `lobattoIIIC6`. -/
theorem lobattoIIIC6_diag_weights_mul_matrix_posSemidef :
    (Matrix.diagonal lobattoIIIC6.weights * lobattoIIIC6.matrix +
      lobattoIIIC6.matrixᵀ * Matrix.diagonal lobattoIIIC6.weights).PosSemidef := by
  have heq : Matrix.diagonal lobattoIIIC6.weights * lobattoIIIC6.matrix +
      lobattoIIIC6.matrixᵀ * Matrix.diagonal lobattoIIIC6.weights =
      Matrix.vecMulVec ![1 / 12, 5 / 12, 5 / 12, 1 / 12] ![1 / 12, 5 / 12, 5 / 12, 1 / 12] +
        (1 / 144 : ℝ) • Matrix.vecMulVec ![1, -Real.sqrt 5, Real.sqrt 5, -1]
          ![1, -Real.sqrt 5, Real.sqrt 5, -1] := by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Fin.sum_univ_four, lobattoIIIC6_weights_0, lobattoIIIC6_weights_1, lobattoIIIC6_weights_2,
      lobattoIIIC6_weights_3, lobattoIIIC6_entry]
    fin_cases i <;> fin_cases j <;> (simp; ring_nf)
  rw [heq]
  exact (posSemidef_vecMulVec_self _).add ((posSemidef_vecMulVec_self _).smul (by norm_num))

/-- Invertibility of `T̂ + Â` for `lobattoIIIC2` with `0 < dt` and `(S * Ttilde r).PosSemidef`. -/
theorem lobattoIIIC2_add_stageCoeffMat_isUnit_of_posDef_symm {k p : ℕ} {dt : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Ttilde : Fin 2 → Matrix (Fin p) (Fin p) ℝ}
    (hdt : 0 < dt) (hS : S.PosDef) (hST : ∀ r : Fin 2, (S * Ttilde r).PosSemidef) :
    IsUnit (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ttilde r)) +
      stageCoeffMat lobattoIIIC2 dt k p).det :=
  stageBlockDiag_add_stageCoeffMat_isUnit_of_posDef_symm lobattoIIIC2_isUnit_matrix_det
    (fun r ↦ by fin_cases r <;> norm_num) lobattoIIIC2_diag_weights_mul_matrix_posSemidef hdt hS hST

/-- Frozen-stage invertibility of `T̂ + Â` for `lobattoIIIC2` (`0 < dt`, `0 ≤ d`). -/
theorem lobattoIIIC2_add_stageCoeffMat_isUnit_of_diag_nonneg {k p : ℕ} {dt : ℝ}
    {Ttilde : Matrix (Fin p) (Fin p) ℝ} (hdt : 0 < dt) {Q : (Matrix (Fin p) (Fin p) ℝ)ˣ}
    {d : Fin p → ℝ} (hd : ∀ i : Fin p, 0 ≤ d i) (hT : Ttilde = Q * Matrix.diagonal d * Q⁻¹) :
    IsUnit (stageBlockDiag (fun _ ↦ blockCollisionMatrix k Ttilde) +
      stageCoeffMat lobattoIIIC2 dt k p).det :=
  stageBlockDiag_add_stageCoeffMat_isUnit_of_diag_nonneg lobattoIIIC2_isUnit_matrix_det
    (fun r ↦ by fin_cases r <;> norm_num) lobattoIIIC2_diag_weights_mul_matrix_posSemidef hdt hd hT

/-- Invertibility of `T̂ + Â` for `lobattoIIIC4` with `0 < dt` and `(S * Ttilde r).PosSemidef`. -/
theorem lobattoIIIC4_add_stageCoeffMat_isUnit_of_posDef_symm {k p : ℕ} {dt : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Ttilde : Fin 3 → Matrix (Fin p) (Fin p) ℝ}
    (hdt : 0 < dt) (hS : S.PosDef) (hST : ∀ r : Fin 3, (S * Ttilde r).PosSemidef) :
    IsUnit (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ttilde r)) +
      stageCoeffMat lobattoIIIC4 dt k p).det :=
  stageBlockDiag_add_stageCoeffMat_isUnit_of_posDef_symm lobattoIIIC4_isUnit_matrix_det
    (fun r ↦ by fin_cases r <;> norm_num) lobattoIIIC4_diag_weights_mul_matrix_posSemidef hdt hS hST

/-- Frozen-stage invertibility of `T̂ + Â` for `lobattoIIIC4` (`0 < dt`, `0 ≤ d`). -/
theorem lobattoIIIC4_add_stageCoeffMat_isUnit_of_diag_nonneg {k p : ℕ} {dt : ℝ}
    {Ttilde : Matrix (Fin p) (Fin p) ℝ} (hdt : 0 < dt) {Q : (Matrix (Fin p) (Fin p) ℝ)ˣ}
    {d : Fin p → ℝ} (hd : ∀ i : Fin p, 0 ≤ d i) (hT : Ttilde = Q * Matrix.diagonal d * Q⁻¹) :
    IsUnit (stageBlockDiag (fun _ ↦ blockCollisionMatrix k Ttilde) +
      stageCoeffMat lobattoIIIC4 dt k p).det :=
  stageBlockDiag_add_stageCoeffMat_isUnit_of_diag_nonneg lobattoIIIC4_isUnit_matrix_det
    (fun r ↦ by fin_cases r <;> norm_num) lobattoIIIC4_diag_weights_mul_matrix_posSemidef hdt hd hT

/-- Invertibility of `T̂ + Â` for `lobattoIIIC6` with `0 < dt` and `(S * Ttilde r).PosSemidef`. -/
theorem lobattoIIIC6_add_stageCoeffMat_isUnit_of_posDef_symm {k p : ℕ} {dt : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Ttilde : Fin 4 → Matrix (Fin p) (Fin p) ℝ}
    (hdt : 0 < dt) (hS : S.PosDef) (hST : ∀ r : Fin 4, (S * Ttilde r).PosSemidef) :
    IsUnit (stageBlockDiag (fun r ↦ blockCollisionMatrix k (Ttilde r)) +
      stageCoeffMat lobattoIIIC6 dt k p).det :=
  stageBlockDiag_add_stageCoeffMat_isUnit_of_posDef_symm lobattoIIIC6_isUnit_matrix_det
    (fun r ↦ by fin_cases r <;> norm_num) lobattoIIIC6_diag_weights_mul_matrix_posSemidef hdt hS hST

/-- Frozen-stage invertibility of `T̂ + Â` for `lobattoIIIC6` (`0 < dt`, `0 ≤ d`). -/
theorem lobattoIIIC6_add_stageCoeffMat_isUnit_of_diag_nonneg {k p : ℕ} {dt : ℝ}
    {Ttilde : Matrix (Fin p) (Fin p) ℝ} (hdt : 0 < dt) {Q : (Matrix (Fin p) (Fin p) ℝ)ˣ}
    {d : Fin p → ℝ} (hd : ∀ i : Fin p, 0 ≤ d i) (hT : Ttilde = Q * Matrix.diagonal d * Q⁻¹) :
    IsUnit (stageBlockDiag (fun _ ↦ blockCollisionMatrix k Ttilde) +
      stageCoeffMat lobattoIIIC6 dt k p).det :=
  stageBlockDiag_add_stageCoeffMat_isUnit_of_diag_nonneg lobattoIIIC6_isUnit_matrix_det
    (fun r ↦ by fin_cases r <;> norm_num) lobattoIIIC6_diag_weights_mul_matrix_posSemidef hdt hd hT

end LobattoProperties

/-! ### Section 4.2: Spatial Finite-Difference Operators and Accuracy -/

section SpatialDiscretization

section PlaneWaves
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

private lemma exp_shift (m k x dx : ℝ) :
    Complex.exp (Complex.I * k * ((x + m * dx : ℝ) : ℂ)) =
      Complex.exp (↑m * Complex.I * ↑(k * dx)) * Complex.exp (Complex.I * k * x) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma real_smul_eq_complex (r : ℝ) (w : E) : r • w = (r : ℂ) • w :=
  (algebraMap_smul ℂ r w).symm

/-- Fourier symbol action of `deltaX1` on `y ↦ exp (i k y) • v` for `0 ≤ a`. -/
theorem deltaX1_planeWave_nonneg {a : ℝ} (ha : 0 ≤ a) (k dx x : ℝ) (v : E) :
    deltaX1 a dx (fun y ↦ Complex.exp (Complex.I * k * y) • v) x =
      ((dx⁻¹ : ℂ) * fourierSymbol1 (k * dx)) • (Complex.exp (Complex.I * k * x) • v) := by
  rw [deltaX1_of_nonneg ha]; simp only [real_smul_eq_complex, ← sub_smul, smul_smul]; congr 1
  rw [show x - dx = x + (-1 : ℝ) * dx by ring, exp_shift, fourierSymbol1_apply]
  push_cast; simp only [neg_mul, one_mul]; ring

/-- Fourier symbol action of `deltaX1` on `y ↦ exp (i k y) • v` for `a < 0`. -/
theorem deltaX1_planeWave_neg {a : ℝ} (ha : a < 0) (k dx x : ℝ) (v : E) :
    deltaX1 a dx (fun y ↦ Complex.exp (Complex.I * k * y) • v) x =
      ((dx⁻¹ : ℂ) * (-star (fourierSymbol1 (k * dx)))) •
        (Complex.exp (Complex.I * k * x) • v) := by
  rw [deltaX1_of_neg ha]; simp only [real_smul_eq_complex, ← sub_smul, smul_smul]; congr 1
  simp only [fourierSymbol1_apply, star_sub, star_one, Complex.star_def, ← Complex.exp_conj,
    map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [show x + dx = x + (1 : ℝ) * dx by ring, exp_shift]; push_cast; simp only [one_mul]; ring

/-- Fourier symbol action of `deltaX2` on `y ↦ exp (i k y) • v` for `0 ≤ a`. -/
theorem deltaX2_planeWave_nonneg {a : ℝ} (ha : 0 ≤ a) (k dx x : ℝ) (v : E) :
    deltaX2 a dx (fun y ↦ Complex.exp (Complex.I * k * y) • v) x =
      ((dx⁻¹ : ℂ) * fourierSymbol2 (k * dx)) • (Complex.exp (Complex.I * k * x) • v) := by
  rw [deltaX2_of_nonneg ha]; simp only [real_smul_eq_complex, smul_smul, ← add_smul, ← sub_smul]
  congr 1; rw [show x + dx = x + (1 : ℝ) * dx by ring, show x - dx = x + (-1 : ℝ) * dx by ring,
    show x - 2 * dx = x + (-2 : ℝ) * dx by ring, exp_shift, exp_shift, exp_shift,
    fourierSymbol2_apply]
  push_cast; simp only [one_mul, neg_mul]; ring

/-- Fourier symbol action of `deltaX2` on `y ↦ exp (i k y) • v` for `a < 0`. -/
theorem deltaX2_planeWave_neg {a : ℝ} (ha : a < 0) (k dx x : ℝ) (v : E) :
    deltaX2 a dx (fun y ↦ Complex.exp (Complex.I * k * y) • v) x =
      ((dx⁻¹ : ℂ) * (-star (fourierSymbol2 (k * dx)))) •
        (Complex.exp (Complex.I * k * x) • v) := by
  rw [deltaX2_of_neg ha]; simp only [real_smul_eq_complex, smul_smul, ← sub_smul, ← add_smul]
  congr 1; rw [show x + dx = x + (1 : ℝ) * dx by ring, show x - dx = x + (-1 : ℝ) * dx by ring,
    show x + 2 * dx = x + (2 : ℝ) * dx by ring, exp_shift, exp_shift, exp_shift]
  simp only [Complex.ofReal_inv, one_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_mul, neg_mul, fourierSymbol2_apply, star_add, star_sub, star_mul',
    star_inv₀, star_ofNat, RCLike.star_def, neg_add_rev, neg_sub, ← Complex.exp_conj,
    map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; rw [map_ofNat (starRingEnd ℂ) 2]; ring_nf

/-- Fourier symbol action of `deltaX4` on `y ↦ exp (i k y) • v`. -/
theorem deltaX4_planeWave (k dx x : ℝ) (v : E) :
    deltaX4 dx (fun y ↦ Complex.exp (Complex.I * k * y) • v) x =
      ((dx⁻¹ : ℂ) * fourierSymbol4 (k * dx)) • (Complex.exp (Complex.I * k * x) • v) := by
  rw [deltaX4_apply]; simp only [real_smul_eq_complex, smul_smul, ← sub_smul, ← add_smul]; congr 1
  have hsin : ∀ m : ℝ, Complex.exp (↑m * Complex.I * ↑(k * dx)) -
      Complex.exp (↑(-m) * Complex.I * ↑(k * dx)) =
      2 * Complex.I * (Real.sin (m * (k * dx)) : ℂ) := fun m ↦ by
    rw [show (↑m * Complex.I * ↑(k * dx) : ℂ) = ↑(m * (k * dx)) * Complex.I by push_cast; ring,
      show (↑(-m) * Complex.I * ↑(k * dx) : ℂ) = ↑(-(m * (k * dx))) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; simp [Complex.cos_neg, Complex.sin_neg]; ring
  rw [show x + dx = x + (1 : ℝ) * dx by ring, show x - dx = x + (-1 : ℝ) * dx by ring,
    show x + 2 * dx = x + (2 : ℝ) * dx by ring, show x - 2 * dx = x + (-2 : ℝ) * dx by ring,
    exp_shift, exp_shift, exp_shift, exp_shift, fourierSymbol4_apply]
  have hs1 : Complex.exp ((1 : ℝ) * Complex.I * ↑(k * dx)) -
      Complex.exp ((-1 : ℝ) * Complex.I * ↑(k * dx)) =
      2 * Complex.I * (Real.sin (k * dx) : ℂ) := by simpa using hsin 1
  have hs2 := hsin 2; push_cast at hs1 hs2 ⊢
  linear_combination (-(1 / 12 : ℂ) * hs2 + (2 / 3 : ℂ) * hs1) *
    ((dx⁻¹ : ℂ) * Complex.exp (Complex.I * k * x))

end PlaneWaves

section TaylorAccuracy

private noncomputable def taylorRem (f : ℝ → ℝ) (n : ℕ) (x dx c : ℝ) : ℝ :=
  f (x + c * dx) - ∑ k ∈ Finset.range (n + 1),
    ((Nat.factorial k : ℝ)⁻¹ * (c * dx) ^ k) * (deriv^[k] f) x

private lemma norm_sub_taylor_le {f : ℝ → ℝ} {x dx M c : ℝ} {n : ℕ}
    (hdx : dx ≠ 0) (hc0 : c ≠ 0) (hc : |c| ≤ 2)
    (hf : ContDiffOn ℝ (n + 1) f (Set.Icc (x - 2 * |dx|) (x + 2 * |dx|)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * |dx|) (x + 2 * |dx|), ‖(deriv^[n + 1] f) y‖ ≤ M) :
    |taylorRem f n x dx c| ≤ M * (|c| * |dx|) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hne : x ≠ x + c * dx := fun h ↦ mul_ne_zero hc0 hdx (by linarith)
  have hcdx_le : |c * dx| ≤ 2 * |dx| := abs_mul c dx ▸ mul_le_mul_of_nonneg_right hc (abs_nonneg dx)
  have hsub : Set.uIcc x (x + c * dx) ⊆ Set.Icc (x - 2 * |dx|) (x + 2 * |dx|) := fun y hy ↦ by
    rcases Set.mem_uIcc.mp hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      exact ⟨by linarith [neg_abs_le (c * dx), abs_nonneg dx],
             by linarith [le_abs_self (c * dx), abs_nonneg dx]⟩
  obtain ⟨x', hx'mem, hx'eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne (hf.mono hsub)
  have hcd_at : ContDiffAt ℝ (n + 1) f x :=
    hf.contDiffAt (Icc_mem_nhds (by linarith [abs_pos.mpr hdx]) (by linarith [abs_pos.mpr hdx]))
  have htay : taylorWithinEval f n (Set.uIcc x (x + c * dx)) x (x + c * dx) =
      ∑ k ∈ Finset.range (n + 1), ((Nat.factorial k : ℝ)⁻¹ * (c * dx) ^ k) * (deriv^[k] f) x := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_cd : ContDiffAt ℝ k f x :=
      hcd_at.of_le (mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne) hk_cd Set.left_mem_uIcc,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iterate]; simp
  rw [htay] at hx'eq
  have hdx'_bound : ‖iteratedDeriv (n + 1) f x'‖ ≤ M :=
    (iteratedDeriv_eq_iterate (f := f) (n := n + 1) ▸ hM x'
      (hsub (Set.uIoo_subset_uIcc_self hx'mem)))
  rw [taylorRem, hx'eq, add_sub_cancel_left]
  simp only [abs_div, abs_mul, abs_pow, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hdx'_bound (by positivity)

/-- **First-order spatial accuracy of `deltaX1`** (`main6.tex`, Sec. 4.2):
for $C^2$ `f` with `‖f''‖ ≤ M` on `[x - 2|Δx|, x + 2|Δx|]`,
`‖δ_x^1 f(x) - f'(x)‖ ≤ (M / 2) |Δx|`. -/
theorem deltaX1_taylor_order_one (a : ℝ) {dx x M : ℝ} {f : ℝ → ℝ} (hdx : dx ≠ 0)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (x - 2 * |dx|) (x + 2 * |dx|)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * |dx|) (x + 2 * |dx|), ‖(deriv^[2] f) y‖ ≤ M) :
    ‖deltaX1 a dx f x - deriv f x‖ ≤ (1 / 2 : ℝ) * M * |dx| := by
  have h0 : |dx| ≠ 0 := abs_ne_zero.mpr hdx
  have hR_eval : ∀ c : ℝ, f (x + c * dx) = f x + c * dx * deriv f x + taylorRem f 1 x dx c :=
    fun c ↦ by simp [taylorRem, Finset.sum_range_succ]
  have hrem : ∀ c : ℝ, |c| = 1 → |taylorRem f 1 x dx c| ≤ M * |dx| ^ 2 / 2 := fun c hc ↦ by
    simpa [Nat.factorial, hc] using norm_sub_taylor_le (c := c) (n := 1) hdx
      (by rintro rfl; norm_num at hc) (by rw [hc]; norm_num) hf hM
  have hfin : ∀ s r : ℝ, |s| = 1 → |r| ≤ M * |dx| ^ 2 / 2 →
      |(s * dx⁻¹) * r| ≤ (1 / 2 : ℝ) * M * |dx| := fun s r hs hr ↦ by
    rw [abs_mul, abs_mul, hs, one_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by field_simp)
  by_cases ha : 0 ≤ a
  · rw [Real.norm_eq_abs, show deltaX1 a dx f x - deriv f x = (-1 * dx⁻¹) * taylorRem f 1 x dx (-1)
      by rw [deltaX1_of_nonneg ha, smul_eq_mul, show x - dx = x + (-1) * dx by ring, hR_eval]
         field_simp; ring]
    exact hfin (-1) _ (by norm_num) (hrem (-1) (by norm_num))
  · rw [Real.norm_eq_abs, show deltaX1 a dx f x - deriv f x = (1 * dx⁻¹) * taylorRem f 1 x dx 1 by
      rw [deltaX1_of_neg (lt_of_not_ge ha), smul_eq_mul, show x + dx = x + 1 * dx by ring, hR_eval]
      field_simp; ring]
    exact hfin 1 _ (by norm_num) (hrem 1 (by norm_num))

/-- **Second-order spatial accuracy of `deltaX2`** (`main6.tex`, Sec. 4.2):
for $C^3$ `f` with `‖f'''‖ ≤ M` on `[x - 2|Δx|, x + 2|Δx|]`,
`‖δ_x^2 f(x) - f'(x)‖ ≤ (4 / 9) M Δx^2`. -/
theorem deltaX2_taylor_order_two (a : ℝ) {dx x M : ℝ} {f : ℝ → ℝ} (hdx : dx ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x - 2 * |dx|) (x + 2 * |dx|)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * |dx|) (x + 2 * |dx|), ‖(deriv^[3] f) y‖ ≤ M) :
    ‖deltaX2 a dx f x - deriv f x‖ ≤ (4 / 9 : ℝ) * M * dx ^ 2 := by
  let R := taylorRem f 2 x dx
  have hR : ∀ c : ℝ, c ≠ 0 → |c| ≤ 2 → |R c| ≤ M * (|c| * |dx|) ^ 3 / 6 := fun c hc0 hc ↦ by
    simpa [R, Nat.factorial] using norm_sub_taylor_le (n := 2) hdx hc0 hc hf hM
  have hR_eval : ∀ c : ℝ, f (x + c * dx) =
      f x + c * dx * deriv f x + (c ^ 2 * dx ^ 2 / 2) * (deriv^[2] f) x + R c :=
    fun c ↦ by simp [R, taylorRem, Finset.sum_range_succ, Nat.factorial]; ring
  have hbound : ∀ {r₁ r₂ r₃ : ℝ}, |r₁| ≤ M * |dx| ^ 3 / 6 → |r₂| ≤ M * |dx| ^ 3 / 6 →
      |r₃| ≤ M * (2 * |dx|) ^ 3 / 6 →
      |dx⁻¹ * ((1 / 3 : ℝ) * r₁ - r₂ + (1 / 6 : ℝ) * r₃)| ≤ (4 / 9 : ℝ) * M * dx ^ 2 := by
    intro r₁ r₂ r₃ h1 h2 h3; rw [abs_mul, abs_inv]
    have htri : |(1 / 3 : ℝ) * r₁ - r₂ + (1 / 6 : ℝ) * r₃| ≤
        (1 / 3 : ℝ) * |r₁| + |r₂| + (1 / 6 : ℝ) * |r₃| :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by simp [abs_mul]))
        (by simp [abs_mul]))
    have h0 : |dx| ≠ 0 := abs_ne_zero.mpr hdx
    have hcomb : |(1 / 3 : ℝ) * r₁ - r₂ + (1 / 6 : ℝ) * r₃| ≤ (4 / 9 : ℝ) * M * |dx| ^ 3 :=
      by ring_nf at h3; linarith
    exact (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq
      (by rw [← sq_abs dx]; field_simp)
  by_cases ha : 0 ≤ a
  · rw [Real.norm_eq_abs, show deltaX2 a dx f x - deriv f x =
        dx⁻¹ * ((1 / 3 : ℝ) * R 1 - R (-1) + (1 / 6 : ℝ) * R (-2)) by
      rw [deltaX2_of_nonneg ha, smul_eq_mul, show x - dx = x + (-1) * dx by ring,
        show x - 2 * dx = x + (-2) * dx by ring, show x + dx = x + 1 * dx by ring,
        hR_eval 1, hR_eval (-1), hR_eval (-2)]; field_simp; ring]
    exact hbound (by simpa using hR 1 (by norm_num) (by norm_num))
      (by simpa using hR (-1) (by norm_num) (by norm_num))
      (by simpa using hR (-2) (by norm_num) (by norm_num))
  · rw [Real.norm_eq_abs, show deltaX2 a dx f x - deriv f x =
        dx⁻¹ * ((1 / 3 : ℝ) * (-R (-1)) - (-R 1) + (1 / 6 : ℝ) * (-R 2)) by
      rw [deltaX2_of_neg (lt_of_not_ge ha), smul_eq_mul, show x - dx = x + (-1) * dx by ring,
        show x + dx = x + 1 * dx by ring, hR_eval 1, hR_eval (-1), hR_eval 2]; field_simp; ring]
    exact hbound (by simpa [abs_neg] using hR (-1) (by norm_num) (by norm_num))
      (by simpa [abs_neg] using hR 1 (by norm_num) (by norm_num))
      (by simpa [abs_neg] using hR 2 (by norm_num) (by norm_num))

/-- **Fourth-order spatial accuracy of `deltaX4`** (`main6.tex`, Sec. 4.2):
for $C^5$ `f` with `‖f^{(5)}‖ ≤ M` on `[x - 2|Δx|, x + 2|Δx|]`,
`‖δ_x^4 f(x) - f'(x)‖ ≤ (1 / 18) M Δx^4`. -/
theorem deltaX4_taylor_order_four {dx x M : ℝ} {f : ℝ → ℝ} (hdx : dx ≠ 0)
    (hf : ContDiffOn ℝ 5 f (Set.Icc (x - 2 * |dx|) (x + 2 * |dx|)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * |dx|) (x + 2 * |dx|), ‖(deriv^[5] f) y‖ ≤ M) :
    ‖deltaX4 dx f x - deriv f x‖ ≤ (1 / 18 : ℝ) * M * dx ^ 4 := by
  let R := taylorRem f 4 x dx
  have hR : ∀ c : ℝ, c ≠ 0 → |c| ≤ 2 → |R c| ≤ M * (|c| * |dx|) ^ 5 / 120 := fun c hc0 hc ↦ by
    simpa [R, Nat.factorial] using norm_sub_taylor_le (n := 4) hdx hc0 hc hf hM
  have hR_eval : ∀ c : ℝ, f (x + c * dx) = f x + c * dx * deriv f x +
      (c ^ 2 * dx ^ 2 / 2) * (deriv^[2] f) x + (c ^ 3 * dx ^ 3 / 6) * (deriv^[3] f) x +
      (c ^ 4 * dx ^ 4 / 24) * (deriv^[4] f) x + R c := fun c ↦ by
    simp [R, taylorRem, Finset.sum_range_succ, Nat.factorial]; norm_num; ring
  rw [Real.norm_eq_abs, show deltaX4 dx f x - deriv f x =
      dx⁻¹ * ((1 / 12 : ℝ) * (R (-2) - R 2) + (2 / 3 : ℝ) * (R 1 - R (-1))) by
    rw [deltaX4_apply, smul_eq_mul, smul_eq_mul, show x + dx = x + 1 * dx by ring,
      show x - dx = x + (-1) * dx by ring, show x - 2 * dx = x + (-2) * dx by ring,
      hR_eval 1, hR_eval (-1), hR_eval 2, hR_eval (-2)]; field_simp; ring, abs_mul, abs_inv]
  have htri : |(1 / 12 : ℝ) * (R (-2) - R 2) + (2 / 3 : ℝ) * (R 1 - R (-1))| ≤
      (1 / 12 : ℝ) * (|R (-2)| + |R 2|) + (2 / 3 : ℝ) * (|R 1| + |R (-1)|) :=
    (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg (by norm_num)]; gcongr; exact abs_sub _ _)
      (by rw [abs_mul, abs_of_nonneg (by norm_num)]; gcongr; exact abs_sub _ _))
  have h1 := hR 1 (by norm_num) (by norm_num); have hm1 := hR (-1) (by norm_num) (by norm_num)
  have h2 := hR 2 (by norm_num) (by norm_num); have hm2 := hR (-2) (by norm_num) (by norm_num)
  calc |dx|⁻¹ * |(1 / 12 : ℝ) * (R (-2) - R 2) + (2 / 3 : ℝ) * (R 1 - R (-1))|
      ≤ |dx|⁻¹ * ((1 / 12 : ℝ) * (M * (|-2| * |dx|) ^ 5 / 120 + M * (|2| * |dx|) ^ 5 / 120) +
          (2 / 3 : ℝ) * (M * (|1| * |dx|) ^ 5 / 120 + M * (|-1| * |dx|) ^ 5 / 120)) :=
        mul_le_mul_of_nonneg_left (htri.trans (by gcongr)) (by positivity)
    _ = (1 / 18 : ℝ) * M * dx ^ 4 := by
        have h0 : |dx| ≠ 0 := abs_ne_zero.mpr hdx; simp only [abs_one, one_mul, abs_neg, abs_two]
        rw [show dx ^ 4 = |dx| ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
        field_simp; ring

end TaylorAccuracy

section MomentCommutation

/-- **Linear commutation of `deltaX4`** with any matrix `M : Matrix m n ℝ`. -/
theorem mulVec_deltaX4 {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (dx x : ℝ) (F : ℝ → n → ℝ) :
    M *ᵥ (fun i ↦ deltaX4 dx (fun y ↦ F y i) x) =
      fun j ↦ deltaX4 dx (fun y ↦ (M *ᵥ F y) j) x := by
  ext j
  simp only [Matrix.mulVec, dotProduct, deltaX4_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_sub, Finset.sum_sub_distrib, mul_left_comm (M j _), ← Finset.mul_sum]

/-- **Moment commutation of `deltaX4` with `blockProj`** (`main6.tex`, Sec. 4.2, L855). -/
theorem blockProj_mulVec_deltaX4 (k p : ℕ) (dx x : ℝ) (F : ℝ → Fin k × Fin p → ℝ) :
    blockProj k p *ᵥ (fun i ↦ deltaX4 dx (fun y ↦ F y i) x) =
      fun j ↦ deltaX4 dx (fun y ↦ (blockProj k p *ᵥ F y) j) x :=
  mulVec_deltaX4 (blockProj k p) dx x F

/-- **Flux-moment commutation of `deltaX4` with `blockProj * kineticVelMatrix`** (`main6.tex`,
Sec. 4.2, L855). -/
theorem blockProj_kineticVelMatrix_mulVec_deltaX4 {k : ℕ} (a : Fin k → ℝ) (p : ℕ) (dx x : ℝ)
    (F : ℝ → Fin k × Fin p → ℝ) :
    blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ (fun i ↦ deltaX4 dx (fun y ↦ F y i) x)) =
      fun j ↦ deltaX4 dx (fun y ↦ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F y)) j) x := by
  rw [Matrix.mulVec_mulVec]
  simpa only [Matrix.mulVec_mulVec] using
    mulVec_deltaX4 (blockProj k p * kineticVelMatrix a p) dx x F

end MomentCommutation

end SpatialDiscretization

end Papers.arxiv_2310_08356
