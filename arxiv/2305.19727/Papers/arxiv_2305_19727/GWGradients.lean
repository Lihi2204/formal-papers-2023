module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_19727.ProximalKernels
public import Papers.arxiv_2305_19727.GWDecomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Unbalanced Low-Rank Gromov–Wasserstein (ULGW): Exact First-Order Gradients

Building on `Papers.arxiv_2305_19727.GWDecomposition`, this module formalizes the ULGW cross
matrix `ulgwCrossMat`, diagonal score vector `ulgwOmega`, and the exact repaired partial gradients
`ulgwGradQ`, `ulgwGradR`, and `ulgwGradG`, verified via exact directional `HasDerivAt` formulas
for `gwFactoredEnergy`.

## Source correspondence

- `sections/contrib.tex`:
  - Proximal KL subproblem `\label{eq-barycenter-ulgw}` and Algorithm 4 `\label{alg-prox-ulgw}`
    gradients (lines 198–217): `ulgwCrossMat`, `ulgwOmega`, `ulgwGradQ`, `ulgwGradR`,
    `ulgwGradG`, `hasDerivAt_gwFactoredEnergy_Q`, `hasDerivAt_gwFactoredEnergy_R`,
    `hasDerivAt_gwFactoredEnergy_g`.

## Formalization Notes

- In `sections/contrib.tex` (lines 202–204 and Algorithm 4 lines
  215–217), the printed ULGW gradient formulas omit the marginal quadratic terms
  `2 A^{⊙ 2} Q 1_r 1_rᵀ` / `2 B^{⊙ 2} R 1_r 1_rᵀ`, flip the cross-term sign from `-4` to `+4`,
  flip the latent gradient sign in `ξ⁽³⁾` from `-4 ω / g²` to `+4 ω / g²`, and drop the factor
  `4` (writing `-ω / g²`) in Algorithm 4 line 217. `ulgwGradQ`, `ulgwGradR`, and `ulgwGradG`
  formalize the exact derivatives (verified via `hasDerivAt_gwFactoredEnergy_{Q,R,g}`); concrete
  `Fin 2` counterexamples appear in `Papers.arxiv_2305_19727.GromovWasserstein`.
-/

public section

noncomputable section

open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Repaired ULGW Gradients and Directional `HasDerivAt` Identities -/

section UnbalancedLowRankGWGradients

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Cross-matrix `M_{A, B}(Q, R, g) = A P B + Aᵀ P Bᵀ` where `P = Q diag(1 / g) Rᵀ`
(simplifying to `2 A P B` when `A` and `B` are symmetric). -/
def ulgwCrossMat (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι κ ℝ :=
  A * factoredCoupling Q R g * B + Aᵀ * factoredCoupling Q R g * Bᵀ

theorem ulgwCrossMat_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwCrossMat A B Q R g =
      A * factoredCoupling Q R g * B + Aᵀ * factoredCoupling Q R g * Bᵀ := (rfl)

theorem ulgwCrossMat_of_symm {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwCrossMat A B Q R g = 2 • (A * factoredCoupling Q R g * B) := by
  rw [ulgwCrossMat_def, hA, hB, two_smul]

/-- Diagonal score vector `ω_l = [Qᵀ A P B R]_{l, l}` where `P = Q diag(1 / g) Rᵀ`. -/
def ulgwOmega (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) : ℝ :=
  (Qᵀ * (A * factoredCoupling Q R g * B) * R) l l

theorem ulgwOmega_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwOmega A B Q R g l = (Qᵀ * (A * factoredCoupling Q R g * B) * R) l l := (rfl)

@[simp, grind =]
theorem ulgwOmega_apply (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwOmega A B Q R g l = (Qᵀ * (A * factoredCoupling Q R g * B) * R) l l := (rfl)

/-- Exact partial gradient `∇_Q gwFactoredEnergy(A, B, Q, R, g)`, equal to
`((A^{⊙2} + (A^{⊙2})ᵀ) Q 1_r) 1_rᵀ - 2 (A P B + Aᵀ P Bᵀ) R diag(1 / g)` with
`P = Q diag(1 / g) Rᵀ`. -/
def ulgwGradQ (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦
    ((Matrix.hadamard A A + (Matrix.hadamard A A)ᵀ) *ᵥ Q.rowSum) i -
      2 * (ulgwCrossMat A B Q R g * R) i l * (g l)⁻¹

theorem ulgwGradQ_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwGradQ A B Q R g = Matrix.of fun i l ↦
      ((Matrix.hadamard A A + (Matrix.hadamard A A)ᵀ) *ᵥ Q.rowSum) i -
        2 * (ulgwCrossMat A B Q R g * R) i l * (g l)⁻¹ := (rfl)

@[simp, grind =]
theorem ulgwGradQ_apply (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (i : ι) (l : ρ) :
    ulgwGradQ A B Q R g i l =
      ((Matrix.hadamard A A + (Matrix.hadamard A A)ᵀ) *ᵥ Q.rowSum) i -
        2 * (ulgwCrossMat A B Q R g * R) i l * (g l)⁻¹ := (rfl)

/-- Symmetric specialization `∇_Q = 2 A^{⊙2} Q 1_r 1_rᵀ - 4 A P B R diag(1 / g)` when
`Aᵀ = A` and `Bᵀ = B`. -/
theorem ulgwGradQ_of_symm {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwGradQ A B Q R g = Matrix.of fun i l ↦
      2 * (Matrix.hadamard A A *ᵥ Q.rowSum) i -
        4 * (A * factoredCoupling Q R g * B * R) i l * (g l)⁻¹ := by
  ext i l
  have hAA : (Matrix.hadamard A A)ᵀ = Matrix.hadamard A A := by
    ext i' j'
    have hij : A j' i' = A i' j' := congr_fun (congr_fun hA i') j'
    simp [Matrix.hadamard_apply, hij]
  rw [ulgwGradQ_apply, Matrix.of_apply, hAA, ulgwCrossMat_of_symm hA hB, _root_.two_smul]
  simp only [Matrix.add_mulVec, two_mul, Matrix.add_mul, Pi.add_apply, Matrix.add_apply]
  ring

/-- Exact partial gradient `∇_R gwFactoredEnergy(A, B, Q, R, g)`, equal to
`((B^{⊙2} + (B^{⊙2})ᵀ) R 1_r) 1_rᵀ - 2 (A P B + Aᵀ P Bᵀ)ᵀ Q diag(1 / g)` with
`P = Q diag(1 / g) Rᵀ`. -/
def ulgwGradR (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix κ ρ ℝ :=
  Matrix.of fun j l ↦
    ((Matrix.hadamard B B + (Matrix.hadamard B B)ᵀ) *ᵥ R.rowSum) j -
      2 * ((ulgwCrossMat A B Q R g)ᵀ * Q) j l * (g l)⁻¹

theorem ulgwGradR_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwGradR A B Q R g = Matrix.of fun j l ↦
      ((Matrix.hadamard B B + (Matrix.hadamard B B)ᵀ) *ᵥ R.rowSum) j -
        2 * ((ulgwCrossMat A B Q R g)ᵀ * Q) j l * (g l)⁻¹ := (rfl)

@[simp, grind =]
theorem ulgwGradR_apply (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (j : κ) (l : ρ) :
    ulgwGradR A B Q R g j l =
      ((Matrix.hadamard B B + (Matrix.hadamard B B)ᵀ) *ᵥ R.rowSum) j -
        2 * ((ulgwCrossMat A B Q R g)ᵀ * Q) j l * (g l)⁻¹ := (rfl)

/-- Symmetric specialization `∇_R = 2 B^{⊙2} R 1_r 1_rᵀ - 4 B Pᵀ A Q diag(1 / g)` when
`Aᵀ = A` and `Bᵀ = B`. -/
theorem ulgwGradR_of_symm {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwGradR A B Q R g = Matrix.of fun j l ↦
      2 * (Matrix.hadamard B B *ᵥ R.rowSum) j -
        4 * (B * (factoredCoupling Q R g)ᵀ * A * Q) j l * (g l)⁻¹ := by
  ext j l
  have hBB : (Matrix.hadamard B B)ᵀ = Matrix.hadamard B B := by
    ext j' k'
    have hjk : B k' j' = B j' k' := congr_fun (congr_fun hB j') k'
    simp [Matrix.hadamard_apply, hjk]
  rw [ulgwGradR_apply, Matrix.of_apply, hBB, ulgwCrossMat_of_symm hA hB, _root_.two_smul,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB]
  simp only [Matrix.add_mulVec, two_mul, Matrix.add_mul, Pi.add_apply, Matrix.add_apply,
    Matrix.mul_assoc]
  ring

/-- Exact partial gradient `∇_g gwFactoredEnergy(A, B, Q, R, g)`, equal to
`2 diag(Qᵀ (A P B + Aᵀ P Bᵀ) R) / g²` with `P = Q diag(1 / g) Rᵀ`. -/
def ulgwGradG (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) : ℝ :=
  2 * (Qᵀ * ulgwCrossMat A B Q R g * R) l l / (g l) ^ 2

theorem ulgwGradG_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwGradG A B Q R g l = 2 * (Qᵀ * ulgwCrossMat A B Q R g * R) l l / (g l) ^ 2 := (rfl)

@[simp, grind =]
theorem ulgwGradG_apply (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwGradG A B Q R g l = 2 * (Qᵀ * ulgwCrossMat A B Q R g * R) l l / (g l) ^ 2 := (rfl)

/-- Symmetric specialization `∇_g = +4 ω / g²` when `Aᵀ = A` and `Bᵀ = B`. -/
theorem ulgwGradG_of_symm {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwGradG A B Q R g l = 4 * ulgwOmega A B Q R g l / (g l) ^ 2 := by
  rw [ulgwGradG_apply, ulgwCrossMat_of_symm hA hB, ulgwOmega_apply, _root_.two_smul,
    Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.add_apply]
  ring

private lemma hasDerivAt_quad_rowSum (M : Matrix ι ι ℝ) (Q dQ : Matrix ι ρ ℝ) :
    HasDerivAt (fun t : ℝ ↦ (M *ᵥ (Q + t • dQ).rowSum) ⬝ᵥ (Q + t • dQ).rowSum)
      (∑ i, ∑ l, dQ i l * ((M + Mᵀ) *ᵥ Q.rowSum) i) 0 := by
  have hfun : (fun t : ℝ ↦ (M *ᵥ (Q + t • dQ).rowSum) ⬝ᵥ (Q + t • dQ).rowSum) =
      fun t ↦ ∑ i, ∑ i', M i i' * (Q.rowSum i' + t * dQ.rowSum i') *
        (Q.rowSum i + t * dQ.rowSum i) := by
    funext t
    have hrow : ∀ i, (Q + t • dQ).rowSum i = Q.rowSum i + t * dQ.rowSum i := fun i ↦ by
      simp only [Matrix.rowSum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, hrow, Finset.sum_mul]
  rw [hfun]
  have hsum :
      (∑ i, ∑ i', M i i' * (dQ.rowSum i' * Q.rowSum i + Q.rowSum i' * dQ.rowSum i)) =
        ∑ i, ∑ l, dQ i l * ((M + Mᵀ) *ᵥ Q.rowSum) i := by
    have hswap : (∑ i, ∑ i', M i i' * (dQ.rowSum i' * Q.rowSum i)) =
        ∑ i, ∑ i', Mᵀ i i' * Q.rowSum i' * dQ.rowSum i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by
        simp [Matrix.transpose_apply]; ring
    have hsplit : (∑ i, ∑ i', M i i' * (dQ.rowSum i' * Q.rowSum i +
        Q.rowSum i' * dQ.rowSum i)) =
        (∑ i, ∑ i', M i i' * (dQ.rowSum i' * Q.rowSum i)) +
        ∑ i, ∑ i', M i i' * (Q.rowSum i' * dQ.rowSum i) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.rowSum_apply]
    have h1 : (∑ i', Mᵀ i i' * (∑ l, Q i' l) * ∑ l, dQ i l) =
        ∑ l, ∑ i', Mᵀ i i' * (∑ l', Q i' l') * dQ i l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]
    have h2 : (∑ i', M i i' * ((∑ l, Q i' l) * ∑ l, dQ i l)) =
        ∑ l, ∑ i', M i i' * ((∑ l', Q i' l') * dQ i l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  rw [← hsum]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun i' _ ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ Q.rowSum i' + t * dQ.rowSum i') (dQ.rowSum i') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dQ.rowSum i')).const_add (Q.rowSum i')
  have h2 : HasDerivAt (fun t : ℝ ↦ Q.rowSum i + t * dQ.rowSum i) (dQ.rowSum i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dQ.rowSum i)).const_add (Q.rowSum i)
  convert ((h1.const_mul (M i i')).mul h2) using 1
  simp
  ring

private lemma inner_mul_left_right (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (P Q : Matrix ι κ ℝ) :
    ⟪A * Q * B, P⟫_ℝ = ⟪Aᵀ * P * Bᵀ, Q⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.trace_transpose ((A * Q * B)ᵀ * P)]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A Q B, ← Matrix.mul_assoc Pᵀ (A * Q) B]
  exact Matrix.trace_mul_comm (Pᵀ * (A * Q)) B

omit [Fintype ι] [Fintype κ] in
private lemma factoredCoupling_add_smul_left (Q dQ : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ)
    (g : ρ → ℝ) (t : ℝ) :
    factoredCoupling (Q + t • dQ) R g = factoredCoupling Q R g + t • factoredCoupling dQ R g := by
  ext i j
  simp only [factoredCoupling_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

omit [Fintype ι] [Fintype κ] in
private lemma factoredCoupling_add_smul_right (Q : Matrix ι ρ ℝ) (R dR : Matrix κ ρ ℝ)
    (g : ρ → ℝ) (t : ℝ) :
    factoredCoupling Q (R + t • dR) g = factoredCoupling Q R g + t • factoredCoupling Q dR g := by
  ext i j
  simp only [factoredCoupling_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma inner_factoredCoupling_left (M : Matrix ι κ ℝ)
    (dQ : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ⟪M, factoredCoupling dQ R g⟫_ℝ = ∑ i, ∑ l, dQ i l * ((M * R) i l * (g l)⁻¹) := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, factoredCoupling_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_factoredCoupling_right (M : Matrix ι κ ℝ)
    (Q : Matrix ι ρ ℝ) (dR : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ⟪M, factoredCoupling Q dR g⟫_ℝ = ∑ j, ∑ l, dR j l * ((Mᵀ * Q) j l * (g l)⁻¹) := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, factoredCoupling_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasDerivAt_bilinear_coupling (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (P dP : Matrix ι κ ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪A * (P + t • dP) * B, P + t • dP⟫_ℝ)
      ⟪A * P * B + Aᵀ * P * Bᵀ, dP⟫_ℝ 0 := by
  have hlin : ∀ t : ℝ, ⟪A * (P + t • dP) * B, P + t • dP⟫_ℝ =
      ⟪A * P * B, P⟫_ℝ + t * ⟪A * P * B + Aᵀ * P * Bᵀ, dP⟫_ℝ +
        t ^ 2 * ⟪A * dP * B, dP⟫_ℝ := fun t ↦ by
    have hexp : A * (P + t • dP) * B = A * P * B + t • (A * dP * B) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hexp, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (t • dP) (A * P * B), real_inner_comm (t • dP) (t • (A * dP * B))]
    simp only [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
    rw [real_inner_comm (A * P * B) dP, real_inner_comm (t • (A * dP * B)) dP]
    simp only [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
      inner_add_left, inner_mul_left_right A B P dP]
    ring
  rw [show (fun t : ℝ ↦ ⟪A * (P + t • dP) * B, P + t • dP⟫_ℝ) =
      fun t ↦ ⟪A * P * B, P⟫_ℝ + t * ⟪A * P * B + Aᵀ * P * Bᵀ, dP⟫_ℝ +
        t ^ 2 * ⟪A * dP * B, dP⟫_ℝ from funext hlin]
  have h1 : HasDerivAt (fun t : ℝ ↦ ⟪A * P * B, P⟫_ℝ +
      t * ⟪A * P * B + Aᵀ * P * Bᵀ, dP⟫_ℝ)
      ⟪A * P * B + Aᵀ * P * Bᵀ, dP⟫_ℝ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      ⟪A * P * B + Aᵀ * P * Bᵀ, dP⟫_ℝ).const_add ⟪A * P * B, P⟫_ℝ
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ⟪A * dP * B, dP⟫_ℝ) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const ⟪A * dP * B, dP⟫_ℝ
  convert h1.add h2 using 1
  rw [add_zero]

/-- Exact directional derivative `d/dt|_{t=0} gwFactoredEnergy A B (Q + t • dQ) R g =
⟨ulgwGradQ A B Q R g, dQ⟩`. -/
theorem hasDerivAt_gwFactoredEnergy_Q (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q dQ : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ gwFactoredEnergy A B (Q + t • dQ) R g)
      ⟪ulgwGradQ A B Q R g, dQ⟫_ℝ 0 := by
  have hQ := hasDerivAt_quad_rowSum (Matrix.hadamard A A) Q dQ
  have hR : HasDerivAt (fun _ : ℝ ↦ (Matrix.hadamard B B *ᵥ R.rowSum) ⬝ᵥ R.rowSum) 0 0 :=
    hasDerivAt_const 0 _
  have hc0 := hasDerivAt_bilinear_coupling A B (factoredCoupling Q R g) (factoredCoupling dQ R g)
  have hc : HasDerivAt (fun t : ℝ ↦ 2 * ⟪A * factoredCoupling (Q + t • dQ) R g * B,
      factoredCoupling (Q + t • dQ) R g⟫_ℝ)
      (2 * ⟪ulgwCrossMat A B Q R g, factoredCoupling dQ R g⟫_ℝ) 0 := by
    simpa only [factoredCoupling_add_smul_left, ulgwCrossMat_def] using hc0.const_mul 2
  have htot := (hQ.add hR).sub hc
  convert htot using 1
  · funext t
    simp [gwFactoredEnergy_def]
  · rw [add_zero, inner_factoredCoupling_left, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [ulgwGradQ_apply]
    ring

/-- Exact directional derivative `d/dt|_{t=0} gwFactoredEnergy A B Q (R + t • dR) g =
⟨ulgwGradR A B Q R g, dR⟩`. -/
theorem hasDerivAt_gwFactoredEnergy_R (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R dR : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ gwFactoredEnergy A B Q (R + t • dR) g)
      ⟪ulgwGradR A B Q R g, dR⟫_ℝ 0 := by
  have hQ : HasDerivAt (fun _ : ℝ ↦ (Matrix.hadamard A A *ᵥ Q.rowSum) ⬝ᵥ Q.rowSum) 0 0 :=
    hasDerivAt_const 0 _
  have hR := hasDerivAt_quad_rowSum (Matrix.hadamard B B) R dR
  have hc0 := hasDerivAt_bilinear_coupling A B (factoredCoupling Q R g) (factoredCoupling Q dR g)
  have hc : HasDerivAt (fun t : ℝ ↦ 2 * ⟪A * factoredCoupling Q (R + t • dR) g * B,
      factoredCoupling Q (R + t • dR) g⟫_ℝ)
      (2 * ⟪ulgwCrossMat A B Q R g, factoredCoupling Q dR g⟫_ℝ) 0 := by
    simpa only [factoredCoupling_add_smul_right, ulgwCrossMat_def] using hc0.const_mul 2
  have htot := (hQ.add hR).sub hc
  convert htot using 1
  · funext t
    simp [gwFactoredEnergy_def]
  · rw [zero_add, inner_factoredCoupling_right, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [ulgwGradR_apply]
    ring

/-- Exact directional derivative `d/dt|_{t=0} gwFactoredEnergy A B Q R (fun l ↦ g l + t * dg l) =
ulgwGradG A B Q R g ⬝ᵥ dg` whenever `∀ l, g l ≠ 0`. -/
theorem hasDerivAt_gwFactoredEnergy_g (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) {g : ρ → ℝ} (hg : ∀ l, g l ≠ 0) (dg : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ gwFactoredEnergy A B Q R (fun l ↦ g l + t * dg l))
      (ulgwGradG A B Q R g ⬝ᵥ dg) 0 := by
  let P : ℝ → Matrix ι κ ℝ := fun t ↦ factoredCoupling Q R (fun l ↦ g l + t * dg l)
  let dP : Matrix ι κ ℝ := Matrix.of fun i j ↦ ∑ l, -(Q i l * R j l * (dg l / (g l) ^ 2))
  have hP0 : P 0 = factoredCoupling Q R g := by
    ext i j; simp [P, factoredCoupling_apply]
  have hEntry : ∀ i j, HasDerivAt (fun t : ℝ ↦ P t i j) (dP i j) 0 := fun i j ↦ by
    simp only [P, factoredCoupling_apply, dP, Matrix.of_apply]
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ g l + t * dg l) (dg l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dg l)).const_add (g l)
    have hinv : HasDerivAt (fun t : ℝ ↦ (g l + t * dg l)⁻¹) (-dg l / (g l) ^ 2) 0 := by
      convert hlin.inv (by simpa using hg l) using 1
      simp only [zero_mul, add_zero]
    convert (hinv.const_mul (Q i l)).mul_const (R j l) using 1
    ring
  have hBilin : HasDerivAt (fun t : ℝ ↦ ⟪A * P t * B, P t⟫_ℝ)
      (⟪A * dP * B, P 0⟫_ℝ + ⟪A * P 0 * B, dP⟫_ℝ) 0 := by
    have hfun : (fun t : ℝ ↦ ⟪A * P t * B, P t⟫_ℝ) =
        fun t ↦ ∑ i, ∑ j, (∑ i', ∑ j', A i i' * P t i' j' * B j' j) * P t i j := by
      funext t
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hfun]
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ i, ∑ j, (∑ i', ∑ j', A i i' * P t i' j' * B j' j) * P t i j)
        (∑ i, ∑ j, ((∑ i', ∑ j', A i i' * dP i' j' * B j' j) * P 0 i j +
          (∑ i', ∑ j', A i i' * P 0 i' j' * B j' j) * dP i j)) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      have hleft : HasDerivAt (fun t : ℝ ↦ ∑ i', ∑ j', A i i' * P t i' j' * B j' j)
          (∑ i', ∑ j', A i i' * dP i' j' * B j' j) 0 :=
        HasDerivAt.fun_sum fun i' _ ↦ HasDerivAt.fun_sum fun j' _ ↦
          ((hEntry i' j').const_mul (A i i')).mul_const (B j' j)
      exact hleft.mul (hEntry i j)
    convert hsum using 1
    simp only [Finset.sum_add_distrib, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_ <;>
      · congr 1; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have hCross : ⟪A * dP * B, P 0⟫_ℝ + ⟪A * P 0 * B, dP⟫_ℝ =
      ⟪ulgwCrossMat A B Q R g, dP⟫_ℝ := by
    rw [hP0, inner_mul_left_right A B (factoredCoupling Q R g) dP,
      add_comm, ← inner_add_left, ulgwCrossMat_def]
  have hConst : HasDerivAt (fun _ : ℝ ↦ (Matrix.hadamard A A *ᵥ Q.rowSum) ⬝ᵥ Q.rowSum +
      (Matrix.hadamard B B *ᵥ R.rowSum) ⬝ᵥ R.rowSum) 0 0 := hasDerivAt_const 0 _
  have hEnergy := hConst.sub (hBilin.const_mul 2)
  convert hEnergy using 1
  · funext t; simp [gwFactoredEnergy_def, P]
  · rw [zero_sub, hCross]
    have hdP : ⟪ulgwCrossMat A B Q R g, dP⟫_ℝ =
        - ∑ l, (Qᵀ * ulgwCrossMat A B Q R g * R) l l / (g l) ^ 2 * dg l := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, dP, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hrhs : -((∑ j, (∑ i, Q i l * ulgwCrossMat A B Q R g i j) * R j l) /
          (g l) ^ 2 * dg l) =
          ∑ i, ∑ j, -(Q i l * ulgwCrossMat A B Q R g i j * R j l / (g l) ^ 2 * dg l) := by
        rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
        have hsub : ∀ j, -((∑ i, Q i l * ulgwCrossMat A B Q R g i j) * R j l /
            (g l) ^ 2 * dg l) =
            ∑ i, -(Q i l * ulgwCrossMat A B Q R g i j * R j l / (g l) ^ 2 * dg l) :=
          fun j ↦ by
            rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
        simp_rw [hsub]
        exact Finset.sum_comm
      rw [hrhs]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdP]
    simp only [dotProduct, ulgwGradG_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring

end UnbalancedLowRankGWGradients

end Papers.arxiv_2305_19727
