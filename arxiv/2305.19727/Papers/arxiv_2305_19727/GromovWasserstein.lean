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

public import Papers.arxiv_2305_19727.GWGradients
public import Papers.arxiv_2305_19727.StrongDuality

/-!
# Unbalanced Low-Rank Gromov–Wasserstein (ULGW): Kernels, Step Operator, and Source Repairs

Building on `Papers.arxiv_2305_19727.GWGradients` and `Papers.arxiv_2305_19727.StrongDuality`,
this module formalizes the Algorithm 4 proximal kernels (`ulgwKernelQ`, `ulgwKernelR`,
`ulgwKernelG`), KL linearization identity `klDivTuple_ulgwKernel_eq`, low-rank cost
factorizations, outer proximal step operator (`ulgwAdaptiveStepSize`, `IsUlgwProxStep`,
`ulgwProxStep`, `ulgwProxStep_spec`, `exists_ulgwProxStep_nonvacuous`), and concrete Case-1
`Fin 2` counterexamples to the gradient and kernel formulas printed in `contrib.tex` (lines
202–205, Algorithm 4 lines 215–217, and line 226).

## Source correspondence

- `sections/contrib.tex`:
  - Proximal KL subproblem `\label{eq-barycenter-ulgw}` and Algorithm 4 `\label{alg-prox-ulgw}`
    (lines 198–227): `ulgwKernelQ`, `ulgwKernelR`, `ulgwKernelG`, `klDivTuple_ulgwKernel_eq`,
    `lowRankCost_mul_factoredCoupling_mul`, `lowRankCost_mul_factoredCoupling_mul_R`,
    `lowRankCost_transpose_mul_factoredCoupling_mul_Q`, `ulgwOmega_lowRank`,
    `hadamardSq_lowRank_mulVec`, `ulgwGradQ_of_symm_lowRank`, `ulgwGradR_of_symm_lowRank`,
    `ulgwAdaptiveStepSize`, `IsUlgwProxStep`, `ulgwProxStep`, `ulgwProxStep_spec`,
    `exists_ulgw_pseudometric_witness`, `exists_ulgwProxStep_nonvacuous`,
    `exists_counterexample_ulgwGrad_printed`.

## Formalization Notes

- In `sections/contrib.tex` (lines 202–205 and Algorithm 4 lines
  215–217), the printed ULGW proximal kernel formulas omit the marginal quadratic terms
  `2 A^{⊙ 2} Q 1_r 1_rᵀ` / `2 B^{⊙ 2} R 1_r 1_rᵀ`, flip the cross-term sign from `-4` to `+4`,
  flip the latent gradient sign in `ξ⁽³⁾` from `-4 ω / g²` to `+4 ω / g²` (`exp(+4 γ ω / g²)`
  instead of `exp(-4 γ ω / g²)`), and drop the factor `4` (writing `-ω / g²`) in Algorithm 4
  line 217; line 226 also prints `B₁ B₂` instead of `B₁ B₂ᵀ`.
  `exists_counterexample_ulgwGrad_printed` proves on a concrete `Fin 2` pseudometric space that
  the printed formulas fail the directional derivative identities verified in `GWGradients`.
-/

public section

noncomputable section

open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Proximal Kernels, Linearization, Low-Rank Factorization, and Proximal Step -/

section UnbalancedLowRankGW

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- First ULGW proximal kernel `ξ⁽¹⁾ = Q ⊙ exp(-γ ∇_Q)`. -/
def ulgwKernelQ (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦ Q i l * Real.exp (-γ * ulgwGradQ A B Q R g i l)

theorem ulgwKernelQ_def (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwKernelQ γ A B Q R g =
      Matrix.of fun i l ↦ Q i l * Real.exp (-γ * ulgwGradQ A B Q R g i l) := (rfl)

@[simp, grind =]
theorem ulgwKernelQ_apply (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (i : ι) (l : ρ) :
    ulgwKernelQ γ A B Q R g i l = Q i l * Real.exp (-γ * ulgwGradQ A B Q R g i l) := (rfl)

/-- Second ULGW proximal kernel `ξ⁽²⁾ = R ⊙ exp(-γ ∇_R)`. -/
def ulgwKernelR (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix κ ρ ℝ :=
  Matrix.of fun j l ↦ R j l * Real.exp (-γ * ulgwGradR A B Q R g j l)

theorem ulgwKernelR_def (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwKernelR γ A B Q R g =
      Matrix.of fun j l ↦ R j l * Real.exp (-γ * ulgwGradR A B Q R g j l) := (rfl)

@[simp, grind =]
theorem ulgwKernelR_apply (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (j : κ) (l : ρ) :
    ulgwKernelR γ A B Q R g j l = R j l * Real.exp (-γ * ulgwGradR A B Q R g j l) := (rfl)

/-- Third ULGW proximal kernel `ξ⁽³⁾ = g ⊙ exp(-γ ∇_g)` (equal to `g ⊙ exp(-4 γ ω / g²)` when
`A` and `B` are symmetric). -/
def ulgwKernelG (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) : ℝ :=
  g l * Real.exp (-γ * ulgwGradG A B Q R g l)

theorem ulgwKernelG_def (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwKernelG γ A B Q R g l = g l * Real.exp (-γ * ulgwGradG A B Q R g l) := (rfl)

@[simp, grind =]
theorem ulgwKernelG_apply (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwKernelG γ A B Q R g l = g l * Real.exp (-γ * ulgwGradG A B Q R g l) := (rfl)

/-- Symmetric specialization `ξ⁽³⁾_l = g_l exp(-4 γ ω_l / g_l²)`. -/
theorem ulgwKernelG_of_symm (γ : ℝ) {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwKernelG γ A B Q R g l = g l * Real.exp (-4 * γ * ulgwOmega A B Q R g l / (g l) ^ 2) := by
  simp only [ulgwKernelG_apply, ulgwGradG_of_symm hA hB]
  congr 2
  ring

/-- Strict positivity of `ulgwKernelQ` when `Q` is strictly positive. -/
theorem isPosMat_ulgwKernelQ (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    IsPosMat (ulgwKernelQ γ A B Q R g) :=
  isPosMat_iff.mpr fun i l ↦ mul_pos (isPosMat_iff.mp hQ i l) (Real.exp_pos _)

/-- Strict positivity of `ulgwKernelR` when `R` is strictly positive. -/
theorem isPosMat_ulgwKernelR (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) {R : Matrix κ ρ ℝ} (hR : IsPosMat R) (g : ρ → ℝ) :
    IsPosMat (ulgwKernelR γ A B Q R g) :=
  isPosMat_iff.mpr fun j l ↦ mul_pos (isPosMat_iff.mp hR j l) (Real.exp_pos _)

/-- Strict positivity of `ulgwKernelG` when `g` is strictly positive. -/
theorem isPosVec_ulgwKernelG (γ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) {g : ρ → ℝ} (hg : IsPosVec g) :
    IsPosVec (ulgwKernelG γ A B Q R g) :=
  isPosVec_iff.mpr fun l ↦ mul_pos (isPosVec_iff.mp hg l) (Real.exp_pos _)

/-- Proximal mirror-descent linearization identity for `(1 / γ) * KL(ζ, ξ_k^{GW})`. -/
theorem klDivTuple_ulgwKernel_eq {γ : ℝ} (hγ : γ ≠ 0) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {Q Q_k : Matrix ι ρ ℝ} {R R_k : Matrix κ ρ ℝ} {g g_k : ρ → ℝ}
    (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g)
    (hQk : IsPosMat Q_k) (hRk : IsPosMat R_k) (hgk : IsPosVec g_k) :
    (1 / γ) * klDivTuple Q (ulgwKernelQ γ A B Q_k R_k g_k)
        R (ulgwKernelR γ A B Q_k R_k g_k) g (ulgwKernelG γ A B Q_k R_k g_k) =
      ⟪ulgwGradQ A B Q_k R_k g_k, Q⟫_ℝ + ⟪ulgwGradR A B Q_k R_k g_k, R⟫_ℝ +
        ulgwGradG A B Q_k R_k g_k ⬝ᵥ g + (1 / γ) * klDivTuple Q Q_k R R_k g g_k +
        (1 / γ) * ((matMass (ulgwKernelQ γ A B Q_k R_k g_k) - matMass Q_k) +
          (matMass (ulgwKernelR γ A B Q_k R_k g_k) - matMass R_k) +
          (vecMass (ulgwKernelG γ A B Q_k R_k g_k) - vecMass g_k)) := by
  have hQ_part : klDivMat Q (ulgwKernelQ γ A B Q_k R_k g_k) =
      klDivMat Q Q_k + γ * ⟪ulgwGradQ A B Q_k R_k g_k, Q⟫_ℝ +
        (matMass (ulgwKernelQ γ A B Q_k R_k g_k) - matMass Q_k) := by
    simp only [klDivMat_def, Matrix.frobenius_real_inner_eq_sum_mul, matMass_def,
      ulgwKernelQ_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegMat_iff.mp hQ _ _) (isPosMat_iff.mp hQk _ _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hR_part : klDivMat R (ulgwKernelR γ A B Q_k R_k g_k) =
      klDivMat R R_k + γ * ⟪ulgwGradR A B Q_k R_k g_k, R⟫_ℝ +
        (matMass (ulgwKernelR γ A B Q_k R_k g_k) - matMass R_k) := by
    simp only [klDivMat_def, Matrix.frobenius_real_inner_eq_sum_mul, matMass_def,
      ulgwKernelR_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegMat_iff.mp hR _ _) (isPosMat_iff.mp hRk _ _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hg_part : klDivVec g (ulgwKernelG γ A B Q_k R_k g_k) =
      klDivVec g g_k + γ * (ulgwGradG A B Q_k R_k g_k ⬝ᵥ g) +
        (vecMass (ulgwKernelG γ A B Q_k R_k g_k) - vecMass g_k) := by
    simp only [klDivVec_def, dotProduct, vecMass_def, ulgwKernelG_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegVec_iff.mp hg _) (isPosVec_iff.mp hgk _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [klDivTuple_def, klDivTuple_def, hQ_part, hR_part, hg_part]
  have hγ_inv : (1 / γ) * γ = 1 := one_div_mul_cancel hγ
  linear_combination
    (⟪ulgwGradQ A B Q_k R_k g_k, Q⟫_ℝ + ⟪ulgwGradR A B Q_k R_k g_k, R⟫_ℝ +
      (ulgwGradG A B Q_k R_k g_k ⬝ᵥ g)) * hγ_inv

/-- Low-rank cost matrix product factorization: when `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ`,
`A P B = A₁ ((A₂ᵀ Q) diag(1 / g) (B₁ᵀ R)ᵀ) B₂ᵀ` where `P = Q diag(1 / g) Rᵀ`. -/
theorem lowRankCost_mul_factoredCoupling_mul {δ₁ δ₂ : Type*} [Fintype δ₁] [Fintype δ₂]
    [DecidableEq ρ] (A₁ A₂ : Matrix ι δ₁ ℝ) (B₁ B₂ : Matrix κ δ₂ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    (A₁ * A₂ᵀ) * factoredCoupling Q R g * (B₁ * B₂ᵀ) =
      A₁ * ((A₂ᵀ * Q) * Matrix.diagonal (fun l ↦ (g l)⁻¹) * (B₁ᵀ * R)ᵀ) * B₂ᵀ := by
  rw [factoredCoupling_eq_mul_diagonal_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Linear-time evaluation of `(A P B) * R` when `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ`. -/
theorem lowRankCost_mul_factoredCoupling_mul_R {δ₁ δ₂ : Type*} [Fintype δ₁] [Fintype δ₂]
    [DecidableEq ρ] (A₁ A₂ : Matrix ι δ₁ ℝ) (B₁ B₂ : Matrix κ δ₂ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    (A₁ * A₂ᵀ) * factoredCoupling Q R g * (B₁ * B₂ᵀ) * R =
      A₁ * (((A₂ᵀ * Q) * Matrix.diagonal (fun l ↦ (g l)⁻¹) * (B₁ᵀ * R)ᵀ) * (B₂ᵀ * R)) := by
  rw [lowRankCost_mul_factoredCoupling_mul]
  simp only [Matrix.mul_assoc]

/-- Linear-time evaluation of `ulgwOmega` when `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ`. -/
theorem ulgwOmega_lowRank {δ₁ δ₂ : Type*} [Fintype δ₁] [Fintype δ₂] [DecidableEq ρ]
    (A₁ A₂ : Matrix ι δ₁ ℝ) (B₁ B₂ : Matrix κ δ₂ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulgwOmega (A₁ * A₂ᵀ) (B₁ * B₂ᵀ) Q R g l =
      ((A₁ᵀ * Q)ᵀ * ((A₂ᵀ * Q) * Matrix.diagonal (fun l' ↦ (g l')⁻¹) * (B₁ᵀ * R)ᵀ) *
        (B₂ᵀ * R)) l l := by
  rw [ulgwOmega_apply, lowRankCost_mul_factoredCoupling_mul,
    show (A₁ᵀ * Q)ᵀ = Qᵀ * A₁ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]]
  simp only [Matrix.mul_assoc]

/-- Linear-time evaluation of `(B * Pᵀ * A) * Q` when `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ`. -/
theorem lowRankCost_transpose_mul_factoredCoupling_mul_Q {δ₁ δ₂ : Type*}
    [Fintype δ₁] [Fintype δ₂] [DecidableEq ρ]
    (A₁ A₂ : Matrix ι δ₁ ℝ) (B₁ B₂ : Matrix κ δ₂ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    (B₁ * B₂ᵀ) * (factoredCoupling Q R g)ᵀ * (A₁ * A₂ᵀ) * Q =
      B₁ * (((B₂ᵀ * R) * Matrix.diagonal (fun l ↦ (g l)⁻¹) * (A₁ᵀ * Q)ᵀ) * (A₂ᵀ * Q)) := by
  rw [factoredCoupling_eq_mul_diagonal_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose,
    show (A₁ᵀ * Q)ᵀ = Qᵀ * A₁ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]]
  simp only [Matrix.mul_assoc]

/-- Khatri–Rao square factorization of `(A₁ * A₂ᵀ)^{⊙ 2} *ᵥ v`: writing
`L_k(i, (d₁, d₂)) = A_k(i, d₁) * A_k(i, d₂)`, we have `(A₁ A₂ᵀ)^{⊙ 2} *ᵥ v = L₁ *ᵥ (L₂ᵀ *ᵥ v)`,
requiring `O(|ι| |δ|²)` operations for fixed rank `|δ|`. -/
theorem hadamardSq_lowRank_mulVec {ι' δ : Type*} [Fintype ι'] [Fintype δ]
    (A₁ A₂ : Matrix ι' δ ℝ) (v : ι' → ℝ) :
    (Matrix.hadamard (A₁ * A₂ᵀ) (A₁ * A₂ᵀ)) *ᵥ v =
      (Matrix.of fun i (p : δ × δ) ↦ A₁ i p.1 * A₁ i p.2) *ᵥ
        ((Matrix.of fun i' (p : δ × δ) ↦ A₂ i' p.1 * A₂ i' p.2)ᵀ *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : (∑ i', (∑ d₁, A₁ i d₁ * A₂ i' d₁) * (∑ d₂, A₁ i d₂ * A₂ i' d₂) * v i') =
      ∑ i', ∑ d₁, ∑ d₂, (A₁ i d₁ * A₁ i d₂) * (A₂ i' d₁ * A₂ i' d₂ * v i') := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [Finset.mul_sum]

/-- Linear-time formula for `ulgwGradQ` when `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ` are symmetric. -/
theorem ulgwGradQ_of_symm_lowRank {δ₁ δ₂ : Type*} [Fintype δ₁] [Fintype δ₂] [DecidableEq ρ]
    {A₁ A₂ : Matrix ι δ₁ ℝ} {B₁ B₂ : Matrix κ δ₂ ℝ}
    (hA : (A₁ * A₂ᵀ)ᵀ = A₁ * A₂ᵀ) (hB : (B₁ * B₂ᵀ)ᵀ = B₁ * B₂ᵀ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwGradQ (A₁ * A₂ᵀ) (B₁ * B₂ᵀ) Q R g = Matrix.of fun i l ↦
      2 * ((Matrix.of fun i' (p : δ₁ × δ₁) ↦ A₁ i' p.1 * A₁ i' p.2) *ᵥ
        ((Matrix.of fun i' (p : δ₁ × δ₁) ↦ A₂ i' p.1 * A₂ i' p.2)ᵀ *ᵥ Q.rowSum)) i -
      4 * (A₁ * (((A₂ᵀ * Q) * Matrix.diagonal (fun l' ↦ (g l')⁻¹) * (B₁ᵀ * R)ᵀ) *
        (B₂ᵀ * R))) i l * (g l)⁻¹ := by
  rw [ulgwGradQ_of_symm hA hB, hadamardSq_lowRank_mulVec, lowRankCost_mul_factoredCoupling_mul_R]

/-- Linear-time formula for `ulgwGradR` when `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ` are symmetric. -/
theorem ulgwGradR_of_symm_lowRank {δ₁ δ₂ : Type*} [Fintype δ₁] [Fintype δ₂] [DecidableEq ρ]
    {A₁ A₂ : Matrix ι δ₁ ℝ} {B₁ B₂ : Matrix κ δ₂ ℝ}
    (hA : (A₁ * A₂ᵀ)ᵀ = A₁ * A₂ᵀ) (hB : (B₁ * B₂ᵀ)ᵀ = B₁ * B₂ᵀ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwGradR (A₁ * A₂ᵀ) (B₁ * B₂ᵀ) Q R g = Matrix.of fun j l ↦
      2 * ((Matrix.of fun j' (p : δ₂ × δ₂) ↦ B₁ j' p.1 * B₁ j' p.2) *ᵥ
        ((Matrix.of fun j' (p : δ₂ × δ₂) ↦ B₂ j' p.1 * B₂ j' p.2)ᵀ *ᵥ R.rowSum)) j -
      4 * (B₁ * (((B₂ᵀ * R) * Matrix.diagonal (fun l' ↦ (g l')⁻¹) * (A₁ᵀ * Q)ᵀ) *
        (A₂ᵀ * Q))) j l * (g l)⁻¹ := by
  rw [ulgwGradR_of_symm hA hB, hadamardSq_lowRank_mulVec,
    lowRankCost_transpose_mul_factoredCoupling_mul_Q]

/-- Adaptive proximal step size `γ_k = γ₀ / max(‖∇_Q‖_∞², ‖∇_R‖_∞², ‖∇_g‖_∞²)` for ULGW. -/
def ulgwAdaptiveStepSize (γ₀ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  γ₀ / max (matInfNorm (ulgwGradQ A B Q R g) ^ 2)
    (max (matInfNorm (ulgwGradR A B Q R g) ^ 2) (vecInfNorm (ulgwGradG A B Q R g) ^ 2))

theorem ulgwAdaptiveStepSize_def (γ₀ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulgwAdaptiveStepSize γ₀ A B Q R g =
      γ₀ / max (matInfNorm (ulgwGradQ A B Q R g) ^ 2)
        (max (matInfNorm (ulgwGradR A B Q R g) ^ 2)
          (vecInfNorm (ulgwGradG A B Q R g) ^ 2)) :=
  (rfl)

theorem ulgwAdaptiveStepSize_nonneg {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    0 ≤ ulgwAdaptiveStepSize γ₀ A B Q R g :=
  div_nonneg hγ₀ (le_max_of_le_left (sq_nonneg _))

theorem ulgwAdaptiveStepSize_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (hnonzero : 0 < max (matInfNorm (ulgwGradQ A B Q R g) ^ 2)
      (max (matInfNorm (ulgwGradR A B Q R g) ^ 2) (vecInfNorm (ulgwGradG A B Q R g) ^ 2))) :
    0 < ulgwAdaptiveStepSize γ₀ A B Q R g :=
  div_pos hγ₀ hnonzero

/-- Specification predicate for a single outer mirror-descent proximal iteration in ULGW:
given `(Q, R, g)` and `γ = ulgwAdaptiveStepSize γ₀ A B Q R g`, `(Q', R', g') ∈ Π_r` minimizes
the proximal KL barycenter objective around the ULGW running kernels. -/
def IsUlgwProxStep (γ₀ τ₁ τ₂ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) : Prop :=
  let γ := ulgwAdaptiveStepSize γ₀ A B Q R g
  let Ξ₁ := ulgwKernelQ γ A B Q R g
  let Ξ₂ := ulgwKernelR γ A B Q R g
  let ξ₃ := ulgwKernelG γ A B Q R g
  (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
    IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
      (lowRankFactorSet ι κ ρ) (Q', R', g')

theorem isUlgwProxStep_def (γ₀ τ₁ τ₂ : ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) :
    IsUlgwProxStep γ₀ τ₁ τ₂ A B a b Q R g Q' R' g' =
      (let γ := ulgwAdaptiveStepSize γ₀ A B Q R g
       let Ξ₁ := ulgwKernelQ γ A B Q R g
       let Ξ₂ := ulgwKernelR γ A B Q R g
       let ξ₃ := ulgwKernelG γ A B Q R g
       (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
         IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
           (lowRankFactorSet ι κ ρ) (Q', R', g')) := (rfl)

/-- Canonical exact outer proximal step operator for ULGW, producing the unique global
minimizer `(Q', R', g') ∈ Π_r⁺` of the proximal KL barycenter subproblem when `γ₀, τ₁, τ₂ > 0`,
`a, b > 0`, `(Q, R, g)` is strictly positive, and the gradient norm is nonzero. -/
def ulgwProxStep [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ τ₁ τ₂ : ℝ} (hγ₀ : 0 < γ₀) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulgwGradQ A B Q R g) ^ 2)
      (max (matInfNorm (ulgwGradR A B Q R g) ^ 2) (vecInfNorm (ulgwGradG A B Q R g) ^ 2))) :
    Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ) :=
  let γ := ulgwAdaptiveStepSize γ₀ A B Q R g
  let hγ : 0 < γ := ulgwAdaptiveStepSize_pos hγ₀ A B Q R g hgrad
  let ex := barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb
    (isPosMat_ulgwKernelQ γ A B hQ R g) (isPosMat_ulgwKernelR γ A B Q hR g)
    (isPosVec_ulgwKernelG γ A B Q R hg)
  (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose)

/-- The canonical ULGW proximal step `ulgwProxStep` lies in `Π_r⁺` and satisfies
`IsUlgwProxStep`. -/
theorem ulgwProxStep_spec [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ τ₁ τ₂ : ℝ} (hγ₀ : 0 < γ₀) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulgwGradQ A B Q R g) ^ 2)
      (max (matInfNorm (ulgwGradR A B Q R g) ^ 2) (vecInfNorm (ulgwGradG A B Q R g) ^ 2))) :
    let next := ulgwProxStep hγ₀ hτ₁ hτ₂ A B ha hb hQ hR hg hgrad
    next ∈ posLowRankFactorSet ι κ ρ ∧
      IsUlgwProxStep γ₀ τ₁ τ₂ A B a b Q R g next.1 next.2.1 next.2.2 := by
  dsimp only [ulgwProxStep]
  set γ := ulgwAdaptiveStepSize γ₀ A B Q R g
  have hγ : 0 < γ := ulgwAdaptiveStepSize_pos hγ₀ A B Q R g hgrad
  have hex := barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb
    (isPosMat_ulgwKernelQ γ A B hQ R g) (isPosMat_ulgwKernelR γ A B Q hR g)
    (isPosVec_ulgwKernelG γ A B Q R hg)
  obtain ⟨f₁Star, h₁Star, f₂Star, h₂Star, hpos, _, _, _, hleast, _⟩ :=
    hex.choose_spec.choose_spec.choose_spec
  refine ⟨hpos, ?_⟩
  rw [isUlgwProxStep_def]
  refine ⟨(mem_posLowRankFactorSet_iff.mp hpos).1, ?_⟩
  intro ζ hζ
  exact hleast.2 ⟨ζ, hζ, rfl⟩

end UnbalancedLowRankGW

section WitnessAndErrata

/-- Non-vacuity witness: there exist nondegenerate `Fin 2` symmetric pseudometric matrices `A, B`,
strictly positive marginals `a, b`, a feasible `Π_r⁺` triplet `(Q, R, g)`, and positive
parameters `γ, τ₁, τ₂` satisfying all ULGW standing hypotheses (`Aᵀ = A`, `Bᵀ = B`, zero
diagonal, nonnegative entries, strict positivity, and nonzero coupling `ulgwOmega ≠ 0`). -/
theorem exists_ulgw_pseudometric_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (γ τ₁ τ₂ : ℝ),
      Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = 0) ∧ (∀ j, B j j = 0) ∧
      IsNonnegMat A ∧ IsNonnegMat B ∧ IsPosVec a ∧ IsPosVec b ∧
      vecMass a = 1 ∧ vecMass b = 1 ∧ (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      0 < γ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < ulgwOmega A B Q R g 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 3
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let b : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let g : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hQpos : IsPosMat Q := isPosMat_iff.mpr fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Q]
  have hRpos : IsPosMat R := isPosMat_iff.mpr fun j l ↦ by
    fin_cases j <;> fin_cases l <;> simp [R]
  have hgpos : IsPosVec g := isPosVec_iff.mpr fun l ↦ by
    fin_cases l <;> simp [g]
  refine ⟨A, B, a, b, Q, R, g, 1, 1, 1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.transpose_apply]
  · ext j k; fin_cases j <;> fin_cases k <;> simp [B, Matrix.transpose_apply]
  · intro i; fin_cases i <;> simp [A]
  · intro j; fin_cases j <;> simp [B]
  · exact isNonnegMat_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  · exact isNonnegMat_iff.mpr fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [B]
  · exact isPosVec_iff.mpr fun i ↦ by fin_cases i <;> simp [a]
  · exact isPosVec_iff.mpr fun j ↦ by fin_cases j <;> simp [b]
  · simp [vecMass_def, a]
  · simp [vecMass_def, b]
  · refine mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
      ⟨hQpos.isNonnegMat, hRpos.isNonnegMat, hgpos.isNonnegVec, ?_, ?_⟩, hQpos, hRpos, hgpos⟩
    · ext l; fin_cases l <;> simp [Matrix.colSum_apply, Q, g] <;> norm_num
    · ext l; fin_cases l <;> simp [Matrix.colSum_apply, R, g] <;> norm_num
  · simp only [ulgwOmega_apply, factoredCoupling_apply, Matrix.mul_apply, Matrix.transpose_apply,
      A, B, Q, R, g, Fin.sum_univ_two]
    norm_num

/-- Non-vacuity witness for `ulgwProxStep` and `ulgwProxStep_spec`: there exist non-degenerate
`Fin 2` symmetric zero-diagonal pseudometric costs `A, B`, `a, b ∈ Δ₂⁺`, and `(Q, R, g) ∈ Π_2⁺`
where the gradient norm is strictly positive and `ulgwProxStep` outputs `(Q', R', g') ∈ Π_2⁺`
satisfying `IsUlgwProxStep`. -/
theorem exists_ulgwProxStep_nonvacuous :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
      (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = 0) ∧ (∀ j, B j j = 0) ∧
      IsNonnegMat A ∧ IsNonnegMat B ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧
      (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      0 < max (matInfNorm (ulgwGradQ A B Q R g) ^ 2)
        (max (matInfNorm (ulgwGradR A B Q R g) ^ 2) (vecInfNorm (ulgwGradG A B Q R g) ^ 2)) ∧
      (Q', R', g') ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      IsUlgwProxStep 1 1 1 A B a b Q R g Q' R' g' := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 3
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  have hA : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.transpose_apply]
  have hB : Bᵀ = B := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [B, Matrix.transpose_apply]
  have hAd : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hBd : ∀ j, B j j = 0 := fun j ↦ by fin_cases j <;> simp [B]
  have hAnn : IsNonnegMat A :=
    isNonnegMat_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hBnn : IsNonnegMat B :=
    isNonnegMat_iff.mpr fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [B]
  have ha_pos : IsPosVec a := isPosVec_iff.mpr fun _ ↦ by norm_num [a]
  have ha_simp : IsPosSimplexVec a := isPosSimplexVec_iff.mpr ⟨ha_pos, by simp [a]⟩
  have hQ_pos : IsPosMat Q := isPosMat_iff.mpr fun _ _ ↦ by norm_num [Q]
  have hcol : Q.colSum = a := funext fun _ ↦ by simp [Matrix.colSum_apply, Q, a]; norm_num
  have hmem : (Q, Q, a) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) :=
    mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
      ⟨hQ_pos.isNonnegMat, hQ_pos.isNonnegMat, ha_pos.isNonnegVec, hcol, hcol⟩,
      hQ_pos, hQ_pos, ha_pos⟩
  have hg0 : 0 < ulgwGradG A B Q Q a 0 := by
    rw [ulgwGradG_of_symm hA hB]
    simp only [ulgwOmega_apply, factoredCoupling_apply, Matrix.mul_apply, Matrix.transpose_apply,
      A, B, Q, a, Fin.sum_univ_two]
    norm_num
  have hgrad : 0 < max (matInfNorm (ulgwGradQ A B Q Q a) ^ 2)
      (max (matInfNorm (ulgwGradR A B Q Q a) ^ 2)
        (vecInfNorm (ulgwGradG A B Q Q a) ^ 2)) :=
    lt_max_of_lt_right (lt_max_of_lt_right (sq_pos_of_pos
      (lt_of_lt_of_le (abs_pos.mpr hg0.ne') (abs_le_vecInfNorm (ulgwGradG A B Q Q a) 0))))
  obtain ⟨hnext_pos, hnext_step⟩ :=
    ulgwProxStep_spec one_pos one_pos one_pos A B ha_pos ha_pos hQ_pos hQ_pos ha_pos hgrad
  exact ⟨A, B, a, a, Q, Q, a, _, _, _, hA, hB, hAd, hBd, hAnn, hBnn, ha_simp, ha_simp,
    hmem, hgrad, hnext_pos, hnext_step⟩

/-- Counterexamples on a concrete `Fin 2` symmetric pseudometric space `(A, B)` with positive
simplex marginals `a, b ∈ Δ₂⁺`, a strictly positive factor triplet `(Q, R, g) ∈ Π₂⁺`, and
nonnegative factorization `B = B₁ B₂ᵀ`:
1. Replacing `∇_Q` with `2 Q 1_r 1_rᵀ + 4 A P B R diag(1/g)` (omitting `A^{⊙2}` and flipping
   the cross sign) fails `HasDerivAt` for `t ↦ gwFactoredEnergy A B (Q + t • dQ) R g`.
2. Replacing `∇_R` with `2 R 1_r 1_rᵀ + 4 B Pᵀ A Q diag(1/g)` (omitting `B^{⊙2}` and flipping
   the cross sign) fails `HasDerivAt` for `t ↦ gwFactoredEnergy A B Q (R + t • dR) g`.
3. Negating the `g`-gradient (`-4 ω / g²`) or dropping the factor of `4` (`-ω / g²`) fails
   `HasDerivAt` for `t ↦ gwFactoredEnergy A B Q R (g + t dg)`.
4. Omitting the transpose in the low-rank cost factor product gives `B₁ B₂ ≠ B₁ B₂ᵀ = B`. -/
theorem exists_counterexample_ulgwGrad_printed :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R dQ dR : Matrix (Fin 2) (Fin 2) ℝ) (g dg : Fin 2 → ℝ)
      (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = 0) ∧ (∀ j, B j j = 0) ∧
      IsNonnegMat A ∧ IsNonnegMat B ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧
      IsNonnegMat B₁ ∧ IsNonnegMat B₂ ∧ B = B₁ * B₂ᵀ ∧
      (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      (let printedGradQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i l ↦
        2 * Q.rowSum i + 4 * (A * factoredCoupling Q R g * B * R) i l * (g l)⁻¹
       let printedGradR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦
        2 * R.rowSum j + 4 * (B * (factoredCoupling Q R g)ᵀ * A * Q) j l * (g l)⁻¹
       let printedGradG_eq : Fin 2 → ℝ := fun l ↦ -4 * ulgwOmega A B Q R g l / (g l) ^ 2
       let printedGradG_alg : Fin 2 → ℝ := fun l ↦ -ulgwOmega A B Q R g l / (g l) ^ 2
       ¬ HasDerivAt (fun t : ℝ ↦ gwFactoredEnergy A B (Q + t • dQ) R g)
          ⟪printedGradQ, dQ⟫_ℝ 0 ∧
       ¬ HasDerivAt (fun t : ℝ ↦ gwFactoredEnergy A B Q (R + t • dR) g)
          ⟪printedGradR, dR⟫_ℝ 0 ∧
       ¬ HasDerivAt (fun t : ℝ ↦ gwFactoredEnergy A B Q R (fun l ↦ g l + t * dg l))
          (printedGradG_eq ⬝ᵥ dg) 0 ∧
       ¬ HasDerivAt (fun t : ℝ ↦ gwFactoredEnergy A B Q R (fun l ↦ g l + t * dg l))
          (printedGradG_alg ⬝ᵥ dg) 0 ∧
       B₁ * B₂ ≠ B₁ * B₂ᵀ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 3
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let b : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let g : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let dQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i l ↦ if i = 0 ∧ l = 0 then 1 else 0
  let dR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦ if j = 0 ∧ l = 0 then 1 else 0
  let dg : Fin 2 → ℝ := ![1, 0]
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 3]]
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![3, 0]]
  have hA : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.transpose_apply]
  have hB : Bᵀ = B := by ext j k; fin_cases j <;> fin_cases k <;> simp [B, Matrix.transpose_apply]
  have hg : ∀ l, g l ≠ 0 := fun l ↦ by fin_cases l <;> simp [g]
  have hQpos : IsPosMat Q := isPosMat_iff.mpr fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Q]
  have hRpos : IsPosMat R := isPosMat_iff.mpr fun j l ↦ by
    fin_cases j <;> fin_cases l <;> simp [R]
  have hgpos : IsPosVec g := isPosVec_iff.mpr fun l ↦ by
    fin_cases l <;> simp [g]
  have hapos : IsPosVec a := isPosVec_iff.mpr fun i ↦ by fin_cases i <;> simp [a]
  have hbpos : IsPosVec b := isPosVec_iff.mpr fun j ↦ by fin_cases j <;> simp [b]
  refine ⟨A, B, a, b, Q, R, dQ, dR, g, dg, B₁, B₂, hA, hB,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [A]
  · intro j; fin_cases j <;> simp [B]
  · exact isNonnegMat_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  · exact isNonnegMat_iff.mpr fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [B]
  · exact isPosSimplexVec_iff.mpr ⟨hapos, by simp [a]⟩
  · exact isPosSimplexVec_iff.mpr ⟨hbpos, by simp [b]⟩
  · exact isNonnegMat_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B₁]
  · exact isNonnegMat_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B₂]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two]
  · refine mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
      ⟨hQpos.isNonnegMat, hRpos.isNonnegMat, hgpos.isNonnegVec, ?_, ?_⟩, hQpos, hRpos, hgpos⟩
    · ext l; fin_cases l <;> simp [Matrix.colSum_apply, Q, g] <;> norm_num
    · ext l; fin_cases l <;> simp [Matrix.colSum_apply, R, g] <;> norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hbad
      have htrue := hasDerivAt_gwFactoredEnergy_Q A B Q dQ R g
      have heq := hbad.unique htrue
      rw [ulgwGradQ_of_symm hA hB] at heq
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply, Matrix.mul_apply,
        Matrix.hadamard_apply, Matrix.mulVec, dotProduct, Matrix.rowSum_apply,
        factoredCoupling_apply, A, B, Q, R, g, dQ, Fin.sum_univ_two] at heq
      norm_num at heq
    · intro hbad
      have htrue := hasDerivAt_gwFactoredEnergy_R A B Q R dR g
      have heq := hbad.unique htrue
      rw [ulgwGradR_of_symm hA hB] at heq
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply, Matrix.mul_apply,
        Matrix.hadamard_apply, Matrix.mulVec, dotProduct, Matrix.rowSum_apply,
        factoredCoupling_apply, Matrix.transpose_apply, A, B, Q, R, g, dR,
        Fin.sum_univ_two] at heq
      norm_num at heq
    · intro hbad
      have htrue := hasDerivAt_gwFactoredEnergy_g A B Q R hg dg
      have heq := hbad.unique htrue
      simp only [dotProduct, ulgwGradG_of_symm hA hB, ulgwOmega_apply, factoredCoupling_apply,
        Matrix.mul_apply, Matrix.transpose_apply, A, B, Q, R, g, dg, Fin.sum_univ_two] at heq
      norm_num at heq
    · intro hbad
      have htrue := hasDerivAt_gwFactoredEnergy_g A B Q R hg dg
      have heq := hbad.unique htrue
      simp only [dotProduct, ulgwGradG_of_symm hA hB, ulgwOmega_apply, factoredCoupling_apply,
        Matrix.mul_apply, Matrix.transpose_apply, A, B, Q, R, g, dg, Fin.sum_univ_two] at heq
      norm_num at heq
    · intro heq
      have h01 := congr_fun (congr_fun heq 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B₁, B₂, Fin.sum_univ_two] at h01
      norm_num at h01

end WitnessAndErrata

end Papers.arxiv_2305_19727
