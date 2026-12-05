module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl H. Johansson,
   "Parameterization-Free Observer Design for Nonlinear Systems: Application to the State
   Estimation of Networked SIR Epidemics", arXiv:2304.03687 (v1),
   https://arxiv.org/abs/2304.03687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03687.ParameterizedDesign

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Parameterization-Free Observer Design: Asymptotic and Exponential Convergence Criteria

This module formalizes Section 5 of Muhammad Umar B. Niazi and
Karl H. Johansson, *"Parameterization-Free Observer Design for Nonlinear Systems: Application to
the State Estimation of Networked SIR Epidemics"* (`arXiv:2304.03687v1`):

1. **Block matrices $\Phi$, $\Gamma$, and $\mathcal{I}$**:
   - `phiMatrix` (`phiMatrix_def`, `isHermitian_phiMatrix`, eq. 16),
     `gammaMatrix` (`gammaMatrix_def`, eq. 17), and `projNfMatrix`
     (`projNfMatrix_def`, $\mathcal{I} = \begin{bmatrix} 0 & 0 \\ 0 & I_{n_f} \end{bmatrix}$,
     line 361).
2. **Proof identities and Theorem 4**:
   - Equation (18) (`\label{eq:GamLamGam}`, `gammaMatrix_mulVec_sum_elim`,
     `dotProduct_projNfMatrix_mulVec`, `gamLamGam_quadForm_eq`, `gamLamGam_quadForm_nonneg`):
     $\begin{bmatrix} \eta - H x \\ \tilde{f} \end{bmatrix}^\top \Lambda
     \begin{bmatrix} \eta - H x \\ \tilde{f} \end{bmatrix} =
     \begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix}^\top \Gamma^\top \Lambda \Gamma
     \begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix} \ge 0$.
   - Equation (19) (`\label{eq:Dot_V_general}`, `dot_V_general_identity`): exact Lyapunov
     derivative decomposition
     $$\dot{V} = -\xi^\top Q \xi + \begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix}^\top
     (\Phi + \Gamma^\top \Lambda \Gamma) \begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix} +
     \begin{bmatrix} \eta - H x \\ \tilde{f} \end{bmatrix}^\top (-\Lambda + \rho \mathcal{I})
     \begin{bmatrix} \eta - H x \\ \tilde{f} \end{bmatrix}.$$
   - Dissipation inequality $\dot{V} \le -\xi^\top Q \xi$ (`neg_lambda_add_smul_projNfMatrix_le`,
     `parameterFree_lyapunov_deriv_le`) and Theorem 4 (`tendsto_error_zero_of_parameterFree`,
     `tendsto_observer_error_zero_of_parameterFree`): under \eqref{eq:general_asymptotic} with
     $P, Q > 0$ and $\rho \ge 0$, the estimation error $\xi(t)$ satisfies a canonical
     `ODE.IsClassKL` bound and globally asymptotically converges to zero for any nonlinearity $f$.
3. **Boxed LMI equivalence (`\label{eq:LMI_general}`, eq. 20) and Corollaries 4.1 & 4.2**:
   - Schur complement equivalence between \eqref{eq:general_asymptotic} and the boxed LMI (20) with
     $\tilde{\Lambda} = \Lambda^{-1}$ (`parameterFree_lmi_block_iff`,
     `inv_le_inv_smul_one_iff_ge_smul_one`, `parameterFree_boxed_lmi_iff`), plus the explicit
     $(R = P L, S = P J)$ linearized block matrix `phiMatrixRS` (`phiMatrixRS_def`,
     `phiMatrixRS_eq_phiMatrix`) and full gain-recovery equivalence
     `exists_parameterFree_boxed_lmi_RS_iff` ($J = P^{-1} S$, $L = P^{-1} R$, lines 366–372).
   - Corollary 4.1 (`exp_decay_error_of_parameterFree_ge_smul`,
     `exp_decay_observer_error_of_parameterFree_ge_smul`): global exponential convergence under
     $Q \ge \alpha P > 0$ ($\alpha > 0$).
   - Corollary 4.2 (`\label{corol:alpha}`, `exp_decay_error_of_parameterFree_alpha_id`,
     `exp_decay_observer_error_of_parameterFree_alpha_id`): global exponential convergence under
     $Q \ge \alpha I_{n_x}$ and $0 < P \le I_{n_x}$ ($\alpha > 0$).
4. **Source Discrepancies 3 & 4 (sharpness and structural necessity)**:
   - `parameterFree_rho_zero_singular_lambda_witness` (Erratum 3, `main_31Mar23.tex:366–371`):
     at $\rho = 0$, \eqref{eq:general_asymptotic} admits singular $\Lambda = 0$ where
     $\tilde{\Lambda} = \Lambda^{-1}$ and $1/\rho$ are undefined; the boxed LMI equivalence
     \eqref{eq:LMI_general} holds strictly for $\rho > 0$ and $\Lambda > 0$.
   - `observerMatrixN_mul_eq_zero_of_parameterFree` and
     `observerMatrixN_mul_eq_zero_of_parameterFree_boxed_lmi` (Erratum 4): any feasible solution
     of Theorem 4 \eqref{eq:general_asymptotic} or the boxed LMI \eqref{eq:LMI_general} with
     $P > 0$ necessarily satisfies the disturbance-decoupling / observer-matching identity
     $N G = (I - L C) G = 0$.

## Main declarations

- `Papers.arxiv_2304_03687.phiMatrix`, `Papers.arxiv_2304_03687.phiMatrix_def`,
  `Papers.arxiv_2304_03687.isHermitian_phiMatrix`,
  `Papers.arxiv_2304_03687.gammaMatrix`, `Papers.arxiv_2304_03687.gammaMatrix_def`,
  `Papers.arxiv_2304_03687.projNfMatrix`, `Papers.arxiv_2304_03687.projNfMatrix_def`,
  `Papers.arxiv_2304_03687.gammaMatrix_mulVec_sum_elim`,
  `Papers.arxiv_2304_03687.dotProduct_projNfMatrix_mulVec`,
  `Papers.arxiv_2304_03687.gamLamGam_quadForm_eq`,
  `Papers.arxiv_2304_03687.gamLamGam_quadForm_nonneg`,
  `Papers.arxiv_2304_03687.dot_V_general_identity`,
  `Papers.arxiv_2304_03687.neg_lambda_add_smul_projNfMatrix_le`,
  `Papers.arxiv_2304_03687.parameterFree_lyapunov_deriv_le`.
- `Papers.arxiv_2304_03687.tendsto_error_zero_of_parameterFree`,
  `Papers.arxiv_2304_03687.tendsto_observer_error_zero_of_parameterFree`.
- `Papers.arxiv_2304_03687.parameterFree_lmi_block_iff`,
  `Papers.arxiv_2304_03687.inv_le_inv_smul_one_iff_ge_smul_one`,
  `Papers.arxiv_2304_03687.parameterFree_boxed_lmi_iff`,
  `Papers.arxiv_2304_03687.phiMatrixRS`, `Papers.arxiv_2304_03687.phiMatrixRS_def`,
  `Papers.arxiv_2304_03687.phiMatrixRS_eq_phiMatrix`,
  `Papers.arxiv_2304_03687.exists_parameterFree_boxed_lmi_RS_iff`.
- `Papers.arxiv_2304_03687.exp_decay_error_of_parameterFree_ge_smul`,
  `Papers.arxiv_2304_03687.exp_decay_observer_error_of_parameterFree_ge_smul`,
  `Papers.arxiv_2304_03687.exp_decay_error_of_parameterFree_alpha_id`,
  `Papers.arxiv_2304_03687.exp_decay_observer_error_of_parameterFree_alpha_id`.
- `Papers.arxiv_2304_03687.parameterFree_rho_zero_singular_lambda_witness`,
  `Papers.arxiv_2304_03687.observerMatrixN_mul_eq_zero_of_parameterFree`,
  `Papers.arxiv_2304_03687.observerMatrixN_mul_eq_zero_of_parameterFree_boxed_lmi`.

## Source correspondence

- `main_31Mar23.tex` (`arXiv:2304.03687v1`), Section 5:
  - Theorem 4.
  - Boxed LMI equivalence (`\label{eq:LMI_general}`, eq. 20, lines 366–372).
  - Corollary 4.1 (lines 376–381) and Corollary 4.2 (`\label{corol:alpha}`, lines 385–391).

## Formalization Notes

- **Erratum 3** (`main_31Mar23.tex:366–371`): the prose introduces \eqref{eq:LMI_general} for
  $\rho \ge 0$, whereas $\tilde{\Lambda} = \Lambda^{-1} \le \frac{1}{\rho} I$ requires $\rho > 0$
  and $\Lambda > 0$; see `parameterFree_rho_zero_singular_lambda_witness`.
- **Erratum 4** (`main_31Mar23.tex:305–372`, `434–436`): any solution of Theorem 4
  \eqref{eq:general_asymptotic} or \eqref{eq:LMI_general} with $P > 0$ necessarily satisfies
  $N G = (I - L C) G = 0$; see `observerMatrixN_mul_eq_zero_of_parameterFree` and
  `observerMatrixN_mul_eq_zero_of_parameterFree_boxed_lmi` (and its consequence for Section 6
  in `Papers/arxiv_2304_03687/NetworkedSIR.lean`).
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2304_03687

/-! ### 1. Block Matrices $\Phi$, $\Gamma$, $\mathcal{I}$ and Theorem 4 Proof Identities -/

private lemma sum_elim_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (x u : m → ℝ) (y v : n → ℝ) :
    Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct]

private lemma transpose_eq_of_isHermitian' {n : Type*} {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    Pᵀ = P := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP i) j

private lemma posSemidef_dotProduct_mulVec_eq_zero_of_quad_eq_zero {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {z : ι → ℝ} (hz : z ⬝ᵥ (X *ᵥ z) = 0)
    (w : ι → ℝ) : w ⬝ᵥ (X *ᵥ z) = 0 := by
  have hXt : Xᵀ = X := transpose_eq_of_isHermitian' hX.isHermitian
  have hsym : z ⬝ᵥ (X *ᵥ w) = w ⬝ᵥ (X *ᵥ z) := by
    calc
      z ⬝ᵥ (X *ᵥ w) = (X *ᵥ w) ⬝ᵥ z := dotProduct_comm _ _
      _ = (w ᵥ* Xᵀ) ⬝ᵥ z := by rw [Matrix.vecMul_transpose]
      _ = w ⬝ᵥ (Xᵀ *ᵥ z) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = w ⬝ᵥ (X *ᵥ z) := by rw [hXt]
  set a : ℝ := w ⬝ᵥ (X *ᵥ w)
  set b : ℝ := w ⬝ᵥ (X *ᵥ z)
  have ha : 0 ≤ a := by
    simpa [a, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 w
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := by
    intro t
    have hpos : 0 ≤ (z + t • w) ⬝ᵥ (X *ᵥ (z + t • w)) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 (z + t • w)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hz, hsym] at hpos
    nlinarith [hpos]
  have hspec := hquad (-b / (a + 1))
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  have ha2 : (0 : ℝ) < a + 2 := by linarith
  have hmul : 0 ≤ (2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a) * (a + 1) ^ 2 :=
    mul_nonneg hspec (sq_nonneg _)
  have halg : (2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a) * (a + 1) ^ 2 =
      -(b ^ 2 * (a + 2)) := by
    field_simp [ha1.ne']
    ring
  rw [halg] at hmul
  have hb2 : b ^ 2 ≤ 0 := by nlinarith
  have hb0 : b ^ 2 = 0 := le_antisymm hb2 (sq_nonneg b)
  exact sq_eq_zero_iff.mp hb0

section ParameterFreeMatrices

variable {n_x n_y n_f n_h : Type*}

/-- Block matrix $\Phi \in \mathbb{R}^{(n_x \oplus n_f) \times (n_x \oplus n_f)}$
(`\label{eq:Phi}`, eq. 16):
$$\Phi = \begin{bmatrix} M^\top P + P M + Q & P N G \\
G^\top N^\top P & -\rho I_{n_f} \end{bmatrix}.$$ -/
def phiMatrix [Fintype n_x] [DecidableEq n_f] (M N : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ)
    (P Q : Matrix n_x n_x ℝ) (ρ : ℝ) : Matrix (n_x ⊕ n_f) (n_x ⊕ n_f) ℝ :=
  Matrix.fromBlocks (Mᵀ * P + P * M + Q) (P * N * G) (Gᵀ * Nᵀ * P) (-ρ • (1 : Matrix n_f n_f ℝ))

/-- Definitional unfolding of `phiMatrix`. -/
theorem phiMatrix_def [Fintype n_x] [DecidableEq n_f] (M N : Matrix n_x n_x ℝ)
    (G : Matrix n_x n_f ℝ) (P Q : Matrix n_x n_x ℝ) (ρ : ℝ) :
    phiMatrix M N G P Q ρ =
      Matrix.fromBlocks (Mᵀ * P + P * M + Q) (P * N * G) (Gᵀ * Nᵀ * P)
        (-ρ • (1 : Matrix n_f n_f ℝ)) := by rfl

/-- When $P$ and $Q$ are symmetric, $\Phi$ is symmetric (`IsHermitian`). -/
theorem isHermitian_phiMatrix [Fintype n_x] [DecidableEq n_f]
    {M N : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {P Q : Matrix n_x n_x ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) (ρ : ℝ) :
    (phiMatrix M N G P Q ρ).IsHermitian := by
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian' hP
  have hQt : Qᵀ = Q := transpose_eq_of_isHermitian' hQ
  change (phiMatrix M N G P Q ρ)ᵀ = phiMatrix M N G P Q ρ
  rw [phiMatrix_def, Matrix.fromBlocks_transpose]
  congr 1
  · rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPt, hQt, add_comm (P * M) (Mᵀ * P)]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, hPt, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
  · rw [Matrix.transpose_smul, Matrix.transpose_one]

/-- Block matrix $\Gamma \in \mathbb{R}^{(n_h \oplus n_f) \times (n_x \oplus n_f)}$
(`\label{eq:Gamma}`, eq. 17):
$$\Gamma = \begin{bmatrix} H - K C & 0_{n_h \times n_f} \\ 0_{n_f \times n_x} & I_{n_f}
\end{bmatrix}.$$ -/
def gammaMatrix [Fintype n_y] [DecidableEq n_f] (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (K : Matrix n_h n_y ℝ) : Matrix (n_h ⊕ n_f) (n_x ⊕ n_f) ℝ :=
  Matrix.fromBlocks (H - K * C) 0 0 (1 : Matrix n_f n_f ℝ)

/-- Definitional unfolding of `gammaMatrix`. -/
theorem gammaMatrix_def [Fintype n_y] [DecidableEq n_f] (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (K : Matrix n_h n_y ℝ) :
    gammaMatrix H C K = Matrix.fromBlocks (H - K * C) 0 0 (1 : Matrix n_f n_f ℝ) := by rfl

/-- Projection block matrix $\mathcal{I} = \begin{bmatrix} 0 & 0 \\ 0 & I_{n_f} \end{bmatrix} \in
\mathbb{R}^{(n_h \oplus n_f) \times (n_h \oplus n_f)}$ (Section 5, proof of Theorem 4,
line 361). -/
def projNfMatrix [DecidableEq n_f] : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ :=
  Matrix.fromBlocks 0 0 0 (1 : Matrix n_f n_f ℝ)

/-- Definitional unfolding of `projNfMatrix`. -/
theorem projNfMatrix_def [DecidableEq n_f] :
    (projNfMatrix : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ) =
      Matrix.fromBlocks 0 0 0 (1 : Matrix n_f n_f ℝ) := by rfl

/-- Action of $\Gamma$ on a block vector $\begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix}$:
$\Gamma \begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix} =
\begin{bmatrix} (H - K C)\xi \\ \tilde{f} \end{bmatrix}$. -/
@[simp, grind =]
theorem gammaMatrix_mulVec_sum_elim [Fintype n_x] [Fintype n_y] [Fintype n_f] [DecidableEq n_f]
    (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (K : Matrix n_h n_y ℝ) (ξ : n_x → ℝ) (fTilde : n_f → ℝ) :
    gammaMatrix H C K *ᵥ Sum.elim ξ fTilde = Sum.elim ((H - K * C) *ᵥ ξ) fTilde := by
  rw [gammaMatrix_def, Matrix.fromBlocks_mulVec]
  simp

/-- Quadratic form of `projNfMatrix`:
$\begin{bmatrix} u \\ v \end{bmatrix}^\top \mathcal{I} \begin{bmatrix} u \\ v \end{bmatrix} =
v^\top v$. -/
@[simp, grind =]
theorem dotProduct_projNfMatrix_mulVec [Fintype n_f] [DecidableEq n_f] [Fintype n_h]
    (u : n_h → ℝ) (v : n_f → ℝ) :
    Sum.elim u v ⬝ᵥ (projNfMatrix *ᵥ Sum.elim u v) = v ⬝ᵥ v := by
  rw [projNfMatrix_def, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]
  simp

/-- **Equation (18), equality part (`\label{eq:GamLamGam}`, lines 338–340)**:
$$\begin{bmatrix} (H - K C)\xi \\ \tilde{f} \end{bmatrix}^\top \Lambda
\begin{bmatrix} (H - K C)\xi \\ \tilde{f} \end{bmatrix} =
\begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix}^\top (\Gamma^\top \Lambda \Gamma)
\begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix}.$$ -/
theorem gamLamGam_quadForm_eq [Fintype n_x] [Fintype n_y] [Fintype n_f] [DecidableEq n_f]
    [Fintype n_h] (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (K : Matrix n_h n_y ℝ) (Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)
    (ξ : n_x → ℝ) (fTilde : n_f → ℝ) :
    Sum.elim ((H - K * C) *ᵥ ξ) fTilde ⬝ᵥ (Λ *ᵥ Sum.elim ((H - K * C) *ᵥ ξ) fTilde) =
      Sum.elim ξ fTilde ⬝ᵥ
        (((gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) *ᵥ Sum.elim ξ fTilde) := by
  calc
    Sum.elim ((H - K * C) *ᵥ ξ) fTilde ⬝ᵥ (Λ *ᵥ Sum.elim ((H - K * C) *ᵥ ξ) fTilde) =
        (gammaMatrix H C K *ᵥ Sum.elim ξ fTilde) ⬝ᵥ
          (Λ *ᵥ (gammaMatrix H C K *ᵥ Sum.elim ξ fTilde)) := by
      rw [gammaMatrix_mulVec_sum_elim]
    _ = ((Sum.elim ξ fTilde) ᵥ* (gammaMatrix H C K)ᵀ) ⬝ᵥ
          (Λ *ᵥ (gammaMatrix H C K *ᵥ Sum.elim ξ fTilde)) := by
      rw [Matrix.vecMul_transpose]
    _ = Sum.elim ξ fTilde ⬝ᵥ
          ((gammaMatrix H C K)ᵀ *ᵥ (Λ *ᵥ (gammaMatrix H C K *ᵥ Sum.elim ξ fTilde))) :=
      (Matrix.dotProduct_mulVec _ _ _).symm
    _ = Sum.elim ξ fTilde ⬝ᵥ
          (((gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) *ᵥ Sum.elim ξ fTilde) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Equation (18), nonnegativity part (`\label{eq:GamLamGam}`, line 339)**:
for any positive semidefinite $\Lambda \ge 0$,
$$\begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix}^\top (\Gamma^\top \Lambda \Gamma)
\begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix} \ge 0.$$ -/
theorem gamLamGam_quadForm_nonneg [Fintype n_x] [Fintype n_y] [Fintype n_f] [DecidableEq n_f]
    [Fintype n_h] (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (K : Matrix n_h n_y ℝ) {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} (hΛ : Λ.PosSemidef)
    (ξ : n_x → ℝ) (fTilde : n_f → ℝ) :
    0 ≤ Sum.elim ξ fTilde ⬝ᵥ
      (((gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) *ᵥ Sum.elim ξ fTilde) := by
  rw [← gamLamGam_quadForm_eq]
  simpa [star_trivial] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΛ).2 (Sum.elim ((H - K * C) *ᵥ ξ) fTilde)

/-- **Equation (19) (`\label{eq:Dot_V_general}`, lines 355–362)**: exact algebraic identity for
the quadratic Lyapunov derivative $\dot{V} = \xi^\top (M^\top P + P M)\xi + 2 \xi^\top P N G
\tilde{f}$:
$$\dot{V} = -\xi^\top Q \xi +
\begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix}^\top (\Phi + \Gamma^\top \Lambda \Gamma)
\begin{bmatrix} \xi \\ \tilde{f} \end{bmatrix} +
\begin{bmatrix} (H - K C)\xi \\ \tilde{f} \end{bmatrix}^\top (-\Lambda + \rho \mathcal{I})
\begin{bmatrix} (H - K C)\xi \\ \tilde{f} \end{bmatrix}.$$ -/
theorem dot_V_general_identity [Fintype n_x] [Fintype n_y] [Fintype n_f] [DecidableEq n_f]
    [Fintype n_h] {M N P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ) (K : Matrix n_h n_y ℝ)
    (Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ) (ρ : ℝ) (hP : P.IsHermitian)
    (ξ : n_x → ℝ) (fTilde : n_f → ℝ) :
    ξ ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ ξ) + 2 * (ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde)) =
      -(ξ ⬝ᵥ (Q *ᵥ ξ)) +
        Sum.elim ξ fTilde ⬝ᵥ
          ((phiMatrix M N G P Q ρ + (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) *ᵥ
            Sum.elim ξ fTilde) +
        Sum.elim ((H - K * C) *ᵥ ξ) fTilde ⬝ᵥ
          ((-Λ + ρ • projNfMatrix) *ᵥ Sum.elim ((H - K * C) *ᵥ ξ) fTilde) := by
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian' hP
  have hcross : fTilde ⬝ᵥ ((Gᵀ * Nᵀ * P) *ᵥ ξ) = ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde) := by
    have hPNGt : (P * N * G)ᵀ = Gᵀ * Nᵀ * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
    calc
      fTilde ⬝ᵥ ((Gᵀ * Nᵀ * P) *ᵥ ξ) = ((P * N * G)ᵀ *ᵥ ξ) ⬝ᵥ fTilde := by
        rw [hPNGt, dotProduct_comm]
      _ = (ξ ᵥ* (P * N * G)) ⬝ᵥ fTilde := by rw [Matrix.mulVec_transpose]
      _ = ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde) := (Matrix.dotProduct_mulVec ξ (P * N * G) fTilde).symm
  have hPhi :
      Sum.elim ξ fTilde ⬝ᵥ (phiMatrix M N G P Q ρ *ᵥ Sum.elim ξ fTilde) =
        ξ ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ ξ) + ξ ⬝ᵥ (Q *ᵥ ξ) +
          2 * (ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde)) - ρ * (fTilde ⬝ᵥ fTilde) := by
    rw [phiMatrix_def, Matrix.fromBlocks_mulVec, sum_elim_dotProduct, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_add, dotProduct_add, Matrix.add_mulVec, dotProduct_add, hcross,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hPhiGam_split :
      Sum.elim ξ fTilde ⬝ᵥ
        ((phiMatrix M N G P Q ρ + (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) *ᵥ
          Sum.elim ξ fTilde) =
      Sum.elim ξ fTilde ⬝ᵥ (phiMatrix M N G P Q ρ *ᵥ Sum.elim ξ fTilde) +
        Sum.elim ((H - K * C) *ᵥ ξ) fTilde ⬝ᵥ
          (Λ *ᵥ Sum.elim ((H - K * C) *ᵥ ξ) fTilde) := by
    rw [Matrix.add_mulVec, dotProduct_add, gamLamGam_quadForm_eq]
  have hLam_split :
      Sum.elim ((H - K * C) *ᵥ ξ) fTilde ⬝ᵥ
        ((-Λ + ρ • projNfMatrix) *ᵥ Sum.elim ((H - K * C) *ᵥ ξ) fTilde) =
      -(Sum.elim ((H - K * C) *ᵥ ξ) fTilde ⬝ᵥ
          (Λ *ᵥ Sum.elim ((H - K * C) *ᵥ ξ) fTilde)) +
        ρ * (fTilde ⬝ᵥ fTilde) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_projNfMatrix_mulVec]
  rw [hPhiGam_split, hPhi, hLam_split]
  ring

/-- If $\rho \ge 0$ and $\Lambda \ge \rho I$ (`(Λ - ρ • 1).PosSemidef`), then
$w^\top (-\Lambda + \rho \mathcal{I}) w \le 0$ for all $w = \begin{bmatrix} u \\ v \end{bmatrix}
\in \mathbb{R}^{n_h \oplus n_f}$ (Section 5, proof of Theorem 4, line 363). -/
theorem neg_lambda_add_smul_projNfMatrix_le [Fintype n_f] [DecidableEq n_f] [Fintype n_h]
    [DecidableEq n_h] {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    (u : n_h → ℝ) (v : n_f → ℝ) :
    Sum.elim u v ⬝ᵥ ((-Λ + ρ • projNfMatrix) *ᵥ Sum.elim u v) ≤ 0 := by
  have h1 : 0 ≤ Sum.elim u v ⬝ᵥ
      ((Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)) *ᵥ Sum.elim u v) := by
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΛρ).2 (Sum.elim u v)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, sum_elim_dotProduct] at h1
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_projNfMatrix_mulVec]
  have hu : 0 ≤ u ⬝ᵥ u := by
    rw [← euclidNorm_sq]
    exact sq_nonneg _
  nlinarith

/-- **Pointwise Lyapunov dissipation under the parameterization-free conditions
\eqref{eq:general_asymptotic}** (Section 5, proof of Theorem 4, line 363):
if $P^\top = P$, $\rho \ge 0$, $\Phi + \Gamma^\top \Lambda \Gamma \le 0$, and $\Lambda \ge \rho I$,
then for every $\xi \in \mathbb{R}^{n_x}$ and every $\tilde{f} \in \mathbb{R}^{n_f}$,
$$\xi^\top (M^\top P + P M)\xi + 2 \xi^\top P N G \tilde{f} \le -\xi^\top Q \xi.$$ -/
theorem parameterFree_lyapunov_deriv_le [Fintype n_x] [Fintype n_y] [Fintype n_f]
    [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {M N P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {K : Matrix n_h n_y ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hP : P.IsHermitian) (hρ : 0 ≤ ρ)
    (hPhiGam : (-(phiMatrix M N G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    (ξ : n_x → ℝ) (fTilde : n_f → ℝ) :
    ξ ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ ξ) + 2 * (ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde)) ≤
      -(ξ ⬝ᵥ (Q *ᵥ ξ)) := by
  rw [dot_V_general_identity (Q := Q) H C K Λ ρ hP ξ fTilde]
  have h1 : 0 ≤ Sum.elim ξ fTilde ⬝ᵥ
      ((-(phiMatrix M N G P Q ρ + (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)) *ᵥ
        Sum.elim ξ fTilde) := by
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPhiGam).2 (Sum.elim ξ fTilde)
  rw [Matrix.neg_mulVec, dotProduct_neg] at h1
  have h2 := neg_lambda_add_smul_projNfMatrix_le hρ hΛρ ((H - K * C) *ᵥ ξ) fTilde
  linarith

/-- **Theorem 4 (`\label{thm:par-free}`, parameterization-free asymptotic observer convergence,
error-trajectory form)**:
if $P, Q \in \mathbb{R}^{n_x \times n_x}$ are positive definite, $\rho \ge 0$, and gain matrices
$J, L \in \mathbb{R}^{n_x \times n_y}$, $K \in \mathbb{R}^{n_h \times n_y}$, and
$\Lambda \in \mathbb{R}^{(n_h \oplus n_f) \times (n_h \oplus n_f)}$ satisfy
\eqref{eq:general_asymptotic_a} $\Phi + \Gamma^\top \Lambda \Gamma \le 0$ and
\eqref{eq:general_asymptotic_b} $\Lambda \ge \rho I$, then for **every** nonlinear function
$f : \mathbb{R}^{n_h} \to \mathbb{R}^{n_f}$ and every solution $\xi(t)$ of the error equation
\eqref{eq:error} on $[0, \infty)$, $\xi(t)$ satisfies a canonical `ODE.IsClassKL` inequality
\eqref{eq:KL_ineq} and globally asymptotically converges to zero:
$\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem tendsto_error_zero_of_parameterFree [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P Q : Matrix n_x n_x ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hρ : 0 ≤ ρ)
    (hPhiGam : (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    {f : (n_h → ℝ) → (n_f → ℝ)} {x ξ : ℝ → n_x → ℝ}
    (hξ : IsErrorTrajectory A G H C J K L f x ξ) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  obtain ⟨γ₁, γ₂, hγ₁, hγ₁₂, hPbounds⟩ := exists_rayleigh_bounds_of_posDef hP
  obtain ⟨γ₃, _, hγ₃, _, hQbounds⟩ := exists_rayleigh_bounds_of_posDef hQ
  refine lyapunov_asymptotic_stability (V := quadLyapunov P) hγ₁ hγ₁₂ hγ₃
    (fun v ↦ by simpa only [quadLyapunov_def] using hPbounds v)
    (fun t ht ↦ hasDerivWithinAt_quadLyapunov_error hP.isHermitian
      (isErrorTrajectory_iff.mp hξ t ht)) (fun t _ ↦ ?_)
  have h1 := parameterFree_lyapunov_deriv_le hP.isHermitian hρ hPhiGam hΛρ (ξ t)
    (tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t))
  have h2 := (hQbounds (ξ t)).1
  linarith

/-- **Theorem 4 (`\label{thm:par-free}`, coupled system-and-observer trajectory form)**:
under \eqref{eq:general_asymptotic_a}–\eqref{eq:general_asymptotic_b} with $P, Q > 0$ and
$\rho \ge 0$, for any nonlinear function $f : \mathbb{R}^{n_h} \to \mathbb{R}^{n_f}$, any system
trajectory $(x, y)$ of \eqref{eq:sys}, and any observer trajectory $(z, \hat{x})$ of
\eqref{eq:obs} on $[0, \infty)$, the estimation error $\xi(t) = \hat{x}(t) - x(t)$ satisfies
$\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem tendsto_observer_error_zero_of_parameterFree [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {P Q : Matrix n_x n_x ℝ} {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hρ : 0 ≤ ρ)
    (hPhiGam : (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    {f : (n_h → ℝ) → (n_f → ℝ)} {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat) :
    Tendsto (fun t ↦ euclidNorm (estimationError (xHat t) (x t))) atTop (𝓝 0) :=
  (tendsto_error_zero_of_parameterFree hP hQ hρ hPhiGam hΛρ
    (isErrorTrajectory_of_system_and_observer hsys hobs)).choose_spec.2.2

end ParameterFreeMatrices

/-! ### 2. Boxed LMI Equivalence (`\label{eq:LMI_general}`, eq. 20) and Corollaries 4.1 & 4.2 -/

section BoxedLMIAndCorollaries

variable {n_x n_y n_f n_h : Type*}

/-- **Schur complement equivalence for the main block LMI in \eqref{eq:LMI_general}** (eq. 20):
for positive definite $\Lambda \in \mathbb{R}^{(n_h \oplus n_f) \times (n_h \oplus n_f)}$ with
$\tilde{\Lambda} = \Lambda^{-1}$,
$$\begin{bmatrix} \Phi & \Gamma^\top \\ \Gamma & -\tilde{\Lambda} \end{bmatrix} \le 0 \iff
\Phi + \Gamma^\top \Lambda \Gamma \le 0.$$ -/
theorem parameterFree_lmi_block_iff [Fintype n_x] [Fintype n_y] [Fintype n_f]
    [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {M N P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {K : Matrix n_h n_y ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} (hΛ : Λ.PosDef) (ρ : ℝ) :
    (-Matrix.fromBlocks (phiMatrix M N G P Q ρ) (gammaMatrix H C K)ᵀ
      (gammaMatrix H C K) (-Λ⁻¹)).PosSemidef ↔
      (-(phiMatrix M N G P Q ρ +
        (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef := by
  rw [neg_fromBlocks_posSemidef_iff hΛ.inv,
    Matrix.nonsing_inv_nonsing_inv Λ ((Matrix.isUnit_iff_isUnit_det Λ).mp hΛ.isUnit)]

/-- For a positive definite matrix $\Lambda$ and scalar $\rho > 0$,
$\Lambda^{-1} \le \rho^{-1} I \iff \Lambda \ge \rho I$ (`\label{eq:LMI_general}`, eq. 20). -/
theorem inv_le_inv_smul_one_iff_ge_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ⁻¹ • (1 : Matrix ι ι ℝ) - Λ⁻¹).PosSemidef ↔
      (Λ - ρ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have h1 : (-(-ρ⁻¹ • (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ)ᵀ * Λ⁻¹ * 1)).PosSemidef ↔
      (ρ⁻¹ • (1 : Matrix ι ι ℝ) - Λ⁻¹).PosSemidef := by
    simp [sub_eq_add_neg, add_comm]
  have h2 : (-Matrix.fromBlocks (-ρ⁻¹ • (1 : Matrix ι ι ℝ)) (1 : Matrix ι ι ℝ)ᵀ
      (1 : Matrix ι ι ℝ) (-Λ)).PosSemidef ↔
      (-(-ρ⁻¹ • (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ)ᵀ * Λ⁻¹ * 1)).PosSemidef :=
    neg_fromBlocks_posSemidef_iff hΛ
  have hD_pos : (ρ⁻¹ • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hρ)
  have hD_inv : (ρ⁻¹ • (1 : Matrix ι ι ℝ))⁻¹ = ρ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul]
  have h3 : (-Matrix.fromBlocks (-Λ) (1 : Matrix ι ι ℝ)ᵀ
      (1 : Matrix ι ι ℝ) (-(ρ⁻¹ • (1 : Matrix ι ι ℝ)))).PosSemidef ↔
      (Λ - ρ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    rw [neg_fromBlocks_posSemidef_iff hD_pos, hD_inv]
    simp [sub_eq_add_neg, add_comm]
  rw [← h1, ← h2, ← h3]
  have hΛt : Λᵀ = Λ := transpose_eq_of_isHermitian' hΛ.isHermitian
  have hHermL : (-Matrix.fromBlocks (-ρ⁻¹ • (1 : Matrix ι ι ℝ)) (1 : Matrix ι ι ℝ)ᵀ
      (1 : Matrix ι ι ℝ) (-Λ)).IsHermitian := by
    change (-Matrix.fromBlocks (-ρ⁻¹ • (1 : Matrix ι ι ℝ)) (1 : Matrix ι ι ℝ)ᵀ
      (1 : Matrix ι ι ℝ) (-Λ))ᵀ = _
    simp [Matrix.fromBlocks_transpose, hΛt]
  have hHermR : (-Matrix.fromBlocks (-Λ) (1 : Matrix ι ι ℝ)ᵀ
      (1 : Matrix ι ι ℝ) (-(ρ⁻¹ • (1 : Matrix ι ι ℝ)))).IsHermitian := by
    change (-Matrix.fromBlocks (-Λ) (1 : Matrix ι ι ℝ)ᵀ
      (1 : Matrix ι ι ℝ) (-(ρ⁻¹ • (1 : Matrix ι ι ℝ))))ᵀ = _
    simp [Matrix.fromBlocks_transpose, hΛt]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hL⟩ ↦ ⟨hHermR, fun z ↦ ?_⟩, fun ⟨_, hR⟩ ↦ ⟨hHermL, fun z ↦ ?_⟩⟩
  · let x : ι → ℝ := z ∘ Sum.inl
    let y : ι → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
    have h := hL (Sum.elim y x)
    rw [hz_eq]
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.fromBlocks_mulVec,
      sum_elim_dotProduct, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, dotProduct_comm y x] at h ⊢
    linarith
  · let x : ι → ℝ := z ∘ Sum.inl
    let y : ι → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
    have h := hR (Sum.elim y x)
    rw [hz_eq]
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.fromBlocks_mulVec,
      sum_elim_dotProduct, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, dotProduct_comm y x] at h ⊢
    linarith

/-- **Complete boxed LMI equivalence (`\label{eq:LMI_general}`, eq. 20)**:
for $\Lambda > 0$ and $\rho > 0$ with $\tilde{\Lambda} = \Lambda^{-1}$ (and arbitrary matrices
$M, N, P, Q, G, H, C, K$), the boxed LMI system \eqref{eq:LMI_general} is equivalent to the
parameterization-free observer design conditions
\eqref{eq:general_asymptotic_a}–\eqref{eq:general_asymptotic_b}. -/
theorem parameterFree_boxed_lmi_iff [Fintype n_x] [Fintype n_y] [Fintype n_f]
    [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {M N P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {K : Matrix n_h n_y ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hΛ : Λ.PosDef) (hρ : 0 < ρ) :
    ((-Matrix.fromBlocks (phiMatrix M N G P Q ρ) (gammaMatrix H C K)ᵀ
        (gammaMatrix H C K) (-Λ⁻¹)).PosSemidef ∧
      (ρ⁻¹ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ) - Λ⁻¹).PosSemidef) ↔
      ((-(phiMatrix M N G P Q ρ +
          (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef ∧
        (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef) :=
  and_congr (parameterFree_lmi_block_iff hΛ ρ)
    (inv_le_inv_smul_one_iff_ge_smul_one hΛ hρ)

/-- Linearized block matrix $\Phi(P, Q, R, S, \rho)$ obtained from \eqref{eq:Phi} by the
change of variables $R = P L$, $S = P J$ (`\label{eq:LMI_general}`, lines 366–372):
$$\Phi(P, Q, R, S, \rho) =
\begin{bmatrix} \mathrm{sym}(P A - R C A - S C) + Q & (P - R C) G \\
G^\top (P - R C)^\top & -\rho I_{n_f} \end{bmatrix}.$$ -/
def phiMatrixRS [Fintype n_x] [Fintype n_y] [DecidableEq n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (C : Matrix n_y n_x ℝ)
    (P Q : Matrix n_x n_x ℝ) (R S : Matrix n_x n_y ℝ) (ρ : ℝ) :
    Matrix (n_x ⊕ n_f) (n_x ⊕ n_f) ℝ :=
  Matrix.fromBlocks (symPart (P * A - R * C * A - S * C) + Q)
    ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-ρ • (1 : Matrix n_f n_f ℝ))

/-- Definitional unfolding of `phiMatrixRS`. -/
theorem phiMatrixRS_def [Fintype n_x] [Fintype n_y] [DecidableEq n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (C : Matrix n_y n_x ℝ)
    (P Q : Matrix n_x n_x ℝ) (R S : Matrix n_x n_y ℝ) (ρ : ℝ) :
    phiMatrixRS A G C P Q R S ρ =
      Matrix.fromBlocks (symPart (P * A - R * C * A - S * C) + Q)
        ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-ρ • (1 : Matrix n_f n_f ℝ)) := by rfl

/-- When $P^\top = P$, $R = P L$, and $S = P J$, `phiMatrixRS` equals `phiMatrix`
(Section 5, line 372). -/
theorem phiMatrixRS_eq_phiMatrix [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [DecidableEq n_f]
    {A P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ} {C : Matrix n_y n_x ℝ}
    {J L : Matrix n_x n_y ℝ} (hP : P.IsHermitian) (ρ : ℝ) :
    phiMatrixRS A G C P Q (P * L) (P * J) ρ =
      phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ := by
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian' hP
  have hsym := symPart_sub_eq_observerMatrixM (A := A) (C := C) (J := J) (L := L) hP
  rw [phiMatrixRS_def, phiMatrix_def, hsym.1, hsym.2]
  congr 1
  rw [Matrix.transpose_mul, hPt, Matrix.mul_assoc]

/-- **Boxed LMI \eqref{eq:LMI_general} equivalence with explicit linearized variables $(R, S)$
and gain recovery $J = P^{-1} S$, $L = P^{-1} R$** (Section 5, lines 366–372):
for $P > 0$, $\Lambda > 0$, and $\rho > 0$ with $\tilde{\Lambda} = \Lambda^{-1}$ (and arbitrary
$Q$), there exist LMI decision matrices $R, S \in \mathbb{R}^{n_x \times n_y}$ satisfying
\eqref{eq:LMI_general} if and only if there exist observer gains
$J, L \in \mathbb{R}^{n_x \times n_y}$
satisfying \eqref{eq:general_asymptotic_a}–\eqref{eq:general_asymptotic_b}. -/
theorem exists_parameterFree_boxed_lmi_RS_iff [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {K : Matrix n_h n_y ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hΛ : Λ.PosDef) (hρ : 0 < ρ) :
    (∃ R S : Matrix n_x n_y ℝ,
      (-Matrix.fromBlocks (phiMatrixRS A G C P Q R S ρ) (gammaMatrix H C K)ᵀ
        (gammaMatrix H C K) (-Λ⁻¹)).PosSemidef ∧
      (ρ⁻¹ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ) - Λ⁻¹).PosSemidef) ↔
    (∃ J L : Matrix n_x n_y ℝ,
      (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
        (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef ∧
      (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef) := by
  have hPunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  constructor
  · rintro ⟨R, S, h1, h2⟩
    refine ⟨P⁻¹ * S, P⁻¹ * R, ?_⟩
    have hPR : P * (P⁻¹ * R) = R := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPunit, Matrix.one_mul]
    have hPS : P * (P⁻¹ * S) = S := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPunit, Matrix.one_mul]
    rw [← hPR, ← hPS, phiMatrixRS_eq_phiMatrix hP.isHermitian] at h1
    exact (parameterFree_boxed_lmi_iff hΛ hρ).mp ⟨h1, h2⟩
  · rintro ⟨J, L, h1, h2⟩
    refine ⟨P * L, P * J, ?_⟩
    rw [phiMatrixRS_eq_phiMatrix hP.isHermitian]
    exact (parameterFree_boxed_lmi_iff hΛ hρ).mpr ⟨h1, h2⟩

/-- **Corollary 4.1 (Section 5, lines 376–381, error-trajectory form)**:
if the parameterization-free condition \eqref{eq:general_asymptotic} is satisfied with
$Q \ge \alpha P > 0$ for some $\alpha > 0$, then for every nonlinearity $f$ and every solution
$\xi(t)$ of the error equation \eqref{eq:error} on $[0, \infty)$,
$\dot{V}(t) \le -\alpha V(\xi(t))$ and the estimation error $\xi(t)$ globally exponentially
converges to zero: there exists $c > 0$ such that
$$\|\xi(t)\|_2 \le c \|\xi(0)\|_2 e^{-(\alpha / 2) t} \quad \forall t \ge 0,$$
and $\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem exp_decay_error_of_parameterFree_ge_smul [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P Q : Matrix n_x n_x ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ α : ℝ}
    (hP : P.PosDef) (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hQα : (Q - α • P).PosSemidef)
    (hPhiGam : (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    {f : (n_h → ℝ) → (n_f → ℝ)} {x ξ : ℝ → n_x → ℝ}
    (hξ : IsErrorTrajectory A G H C J K L f x ξ) :
    (∀ t ≥ 0, quadLyapunov P (ξ t) ≤ quadLyapunov P (ξ 0) * Real.exp (-α * t)) ∧
      ∃ c > 0, (∀ t ≥ 0, euclidNorm (ξ t) ≤ c * euclidNorm (ξ 0) * Real.exp (-(α / 2) * t)) ∧
        Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  obtain ⟨γ₁, γ₂, hγ₁, hγ₁₂, hPbounds⟩ := exists_rayleigh_bounds_of_posDef hP
  have hdec : ∀ t ≥ 0,
      ξ t ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ t) +
        2 * (ξ t ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
          tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t))) ≤
      -α * quadLyapunov P (ξ t) := by
    intro t _
    have h1 := parameterFree_lyapunov_deriv_le hP.isHermitian hρ hPhiGam hΛρ (ξ t)
      (tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t))
    have h2 : 0 ≤ ξ t ⬝ᵥ ((Q - α • P) *ᵥ ξ t) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQα).2 (ξ t)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h2
    rw [quadLyapunov_def]
    linarith
  have hexp := lyapunov_exponential_stability (V := quadLyapunov P) hγ₁ hγ₁₂ hα
    (fun v ↦ by simpa only [quadLyapunov_def] using hPbounds v)
    (fun t ht ↦ hasDerivWithinAt_quadLyapunov_error hP.isHermitian
      (isErrorTrajectory_iff.mp hξ t ht)) hdec
  exact ⟨hexp.1, ⟨Real.sqrt (γ₂ / γ₁), Real.sqrt_pos.mpr (div_pos (hγ₁.trans hγ₁₂) hγ₁),
    hexp.2.1, hexp.2.2⟩⟩

/-- **Corollary 4.1 (coupled system-and-observer trajectory form)**:
if \eqref{eq:general_asymptotic} holds with $Q \ge \alpha P > 0$ for $\alpha > 0$, then for any
system trajectory $(x, y)$ of \eqref{eq:sys} and observer trajectory $(z, \hat{x})$ of
\eqref{eq:obs} on $[0, \infty)$, the estimation error $\xi(t) = \hat{x}(t) - x(t)$ decays
exponentially to zero. -/
theorem exp_decay_observer_error_of_parameterFree_ge_smul [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {P Q : Matrix n_x n_x ℝ} {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ α : ℝ}
    (hP : P.PosDef) (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hQα : (Q - α • P).PosSemidef)
    (hPhiGam : (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    {f : (n_h → ℝ) → (n_f → ℝ)} {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat) :
    ∃ c > 0, (∀ t ≥ 0, euclidNorm (estimationError (xHat t) (x t)) ≤
        c * euclidNorm (estimationError (xHat 0) (x 0)) * Real.exp (-(α / 2) * t)) ∧
      Tendsto (fun t ↦ euclidNorm (estimationError (xHat t) (x t))) atTop (𝓝 0) :=
  (exp_decay_error_of_parameterFree_ge_smul hP hρ hα hQα hPhiGam hΛρ
    (isErrorTrajectory_of_system_and_observer hsys hobs)).2

/-- **Corollary 4.2 (`\label{corol:alpha}`, Section 5, lines 385–391, error-trajectory form)**:
if the parameterization-free condition \eqref{eq:general_asymptotic} is satisfied with
$Q \ge \alpha I_{n_x}$ and $0 < P \le I_{n_x}$ for some $\alpha > 0$, then for every nonlinearity
$f$ and every solution $\xi(t)$ of the error equation \eqref{eq:error} on $[0, \infty)$,
$\dot{V}(t) \le -\alpha \|\xi(t)\|_2^2 \le -\alpha V(\xi(t))$ and the estimation error $\xi(t)$
globally exponentially converges to zero: there exists $c > 0$ such that
$$\|\xi(t)\|_2 \le c \|\xi(0)\|_2 e^{-(\alpha / 2) t} \quad \forall t \ge 0,$$
and $\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem exp_decay_error_of_parameterFree_alpha_id [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P Q : Matrix n_x n_x ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ α : ℝ}
    (hP : P.PosDef) (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hQα : (Q - α • (1 : Matrix n_x n_x ℝ)).PosSemidef)
    (hPI : ((1 : Matrix n_x n_x ℝ) - P).PosSemidef)
    (hPhiGam : (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    {f : (n_h → ℝ) → (n_f → ℝ)} {x ξ : ℝ → n_x → ℝ}
    (hξ : IsErrorTrajectory A G H C J K L f x ξ) :
    (∀ t ≥ 0, quadLyapunov P (ξ t) ≤ quadLyapunov P (ξ 0) * Real.exp (-α * t)) ∧
      ∃ c > 0, (∀ t ≥ 0, euclidNorm (ξ t) ≤ c * euclidNorm (ξ 0) * Real.exp (-(α / 2) * t)) ∧
        Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  have hQP : (Q - α • P).PosSemidef := by
    have h2 : (α • ((1 : Matrix n_x n_x ℝ) - P)).PosSemidef := hPI.smul hα.le
    have hsum := hQα.add h2
    have heq : Q - α • (1 : Matrix n_x n_x ℝ) + α • ((1 : Matrix n_x n_x ℝ) - P) = Q - α • P := by
      rw [smul_sub]
      abel
    rwa [heq] at hsum
  exact exp_decay_error_of_parameterFree_ge_smul hP hρ hα hQP hPhiGam hΛρ hξ

/-- **Corollary 4.2 (`\label{corol:alpha}`, coupled system-and-observer trajectory form)**:
if \eqref{eq:general_asymptotic} holds with $Q \ge \alpha I_{n_x}$ and $0 < P \le I_{n_x}$ for
$\alpha > 0$, then for any system trajectory $(x, y)$ of \eqref{eq:sys} and observer trajectory
$(z, \hat{x})$ of \eqref{eq:obs} on $[0, \infty)$, the estimation error $\xi(t) = \hat{x}(t) - x(t)$
decays exponentially to zero. -/
theorem exp_decay_observer_error_of_parameterFree_alpha_id [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {P Q : Matrix n_x n_x ℝ} {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ α : ℝ}
    (hP : P.PosDef) (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hQα : (Q - α • (1 : Matrix n_x n_x ℝ)).PosSemidef)
    (hPI : ((1 : Matrix n_x n_x ℝ) - P).PosSemidef)
    (hPhiGam : (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef)
    {f : (n_h → ℝ) → (n_f → ℝ)} {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat) :
    ∃ c > 0, (∀ t ≥ 0, euclidNorm (estimationError (xHat t) (x t)) ≤
        c * euclidNorm (estimationError (xHat 0) (x 0)) * Real.exp (-(α / 2) * t)) ∧
      Tendsto (fun t ↦ euclidNorm (estimationError (xHat t) (x t))) atTop (𝓝 0) :=
  (exp_decay_error_of_parameterFree_alpha_id hP hρ hα hQα hPI hPhiGam hΛρ
    (isErrorTrajectory_of_system_and_observer hsys hobs)).2

end BoxedLMIAndCorollaries

/-! ### 3. Source Discrepancies 3 & 4: $\rho = 0$ Boundary and Structural Necessity $N G = 0$ -/

section SourceErrataSection5

variable {n_x n_y n_f n_h : Type*}

/-- **Source Erratum 3 witness (`main_31Mar23.tex:366–371`, boxed LMI \eqref{eq:LMI_general})**:
the prose states that \eqref{eq:LMI_general} with $\tilde{\Lambda} = \Lambda^{-1} \le
\frac{1}{\rho} I$ is obtained *"by choosing some $\rho \ge 0$"*, whereas $1/\rho$ and
$\Lambda^{-1}$ are undefined at $\rho = 0$ and singular $\Lambda$. On a genuine $2$-dimensional
system ($A = -I_2$, $G = H = C = I_2$, $L = I_2$, $J = 2 I_2$, $K = 0$, $P = Q = I_2$),
Theorem 4's condition \eqref{eq:general_asymptotic} holds with $\rho = 0$ and singular
$\Lambda = 0$ ($\det \Lambda = 0$). -/
theorem parameterFree_rho_zero_singular_lambda_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Λ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 0
    P.PosDef ∧ Q.PosDef ∧
      (-(phiMatrix (observerMatrixM A C J L) (observerMatrixN C L) G P Q 0 +
        (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef ∧
      (Λ - (0 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).PosSemidef ∧
      Λ.det = 0 := by
  dsimp only
  have hM : observerMatrixM (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1 =
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [observerMatrixM_def]
  have hN : observerMatrixN (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simp [observerMatrixN_def]
  have hPhi_eq : -(phiMatrix (observerMatrixM (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (observerMatrixN (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0 +
      (gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)ᵀ * 0 *
        gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) =
      Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 0 := by
    rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, hM, hN, phiMatrix_def, Matrix.fromBlocks_neg]
    congr 1
    · ext i j
      by_cases hij : i = j <;> simp [hij]; norm_num
    · simp
    · simp
    · simp
  have hPhi_psd : (-(phiMatrix (observerMatrixM (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (observerMatrixN (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0 +
      (gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)ᵀ * 0 *
        gammaMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)).PosSemidef := by
    rw [hPhi_eq]
    have hHerm : (Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      change (Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = _
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_zero]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun z ↦ ?_⟩
    let x : Fin 2 → ℝ := z ∘ Sum.inl
    let y : Fin 2 → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq]
    simp only [star_trivial, Matrix.fromBlocks_mulVec, sum_elim_dotProduct, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, dotProduct_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hx : 0 ≤ x ⬝ᵥ x := by
      rw [← euclidNorm_sq]
      exact sq_nonneg _
    linarith
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, hPhi_psd, ?_, Matrix.det_zero⟩
  simp [Matrix.PosSemidef.zero]

/-- **Source Erratum 4 (Structural necessity $N G = 0$ for Theorem 4)**:
if $P > 0$ and matrices $(M, N, K, Q, \Lambda, \rho)$ satisfy
$\Phi + \Gamma^\top \Lambda \Gamma \le 0$ and $\Lambda \ge \rho I$, then necessarily
$N G = 0$ (in particular, for $N = I_{n_x} - L C$, $(I_{n_x} - L C) G = 0$, i.e., $L C G = G$).

Proof idea: evaluating both PSD inequalities on $\begin{bmatrix} 0 \\ v \end{bmatrix}$ forces
the $(2,2)$-block of $\Lambda - \rho I$ to vanish identically; positive semidefiniteness of
$\Lambda - \rho I$ then forces the off-diagonal block $\Lambda_{12} = 0$, and positive
semidefiniteness of $-(\Phi + \Gamma^\top \Lambda \Gamma)$ then forces $P N G = 0$, hence
$N G = 0$ by invertibility of $P > 0$. -/
theorem observerMatrixN_mul_eq_zero_of_parameterFree [Fintype n_x]
    [Fintype n_y] [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {M N P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {K : Matrix n_h n_y ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hP : P.PosDef)
    (hPhiGam : (-(phiMatrix M N G P Q ρ +
      (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)).PosSemidef)
    (hΛρ : (Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)).PosSemidef) :
    N * G = 0 := by
  classical
  have hphi0 : ∀ v : n_f → ℝ,
      Sum.elim (0 : n_x → ℝ) v ⬝ᵥ
        (phiMatrix M N G P Q ρ *ᵥ Sum.elim (0 : n_x → ℝ) v) = -(ρ * (v ⬝ᵥ v)) := by
    intro v
    rw [phiMatrix_def, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]
    simp [Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad_zero : ∀ v : n_f → ℝ,
      Sum.elim (0 : n_h → ℝ) v ⬝ᵥ
        ((Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)) *ᵥ Sum.elim (0 : n_h → ℝ) v) = 0 := by
    intro v
    have h1 : 0 ≤ Sum.elim (0 : n_h → ℝ) v ⬝ᵥ
        ((Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)) *ᵥ Sum.elim (0 : n_h → ℝ) v) := by
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΛρ).2 (Sum.elim (0 : n_h → ℝ) v)
    have h2 : 0 ≤ Sum.elim (0 : n_x → ℝ) v ⬝ᵥ
        ((-(phiMatrix M N G P Q ρ + (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)) *ᵥ
          Sum.elim (0 : n_x → ℝ) v) := by
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPhiGam).2 (Sum.elim (0 : n_x → ℝ) v)
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
      ← gamLamGam_quadForm_eq, Matrix.mulVec_zero, hphi0 v] at h2
    have hsub : Sum.elim (0 : n_h → ℝ) v ⬝ᵥ
        ((Λ - ρ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ)) *ᵥ Sum.elim (0 : n_h → ℝ) v) =
        Sum.elim (0 : n_h → ℝ) v ⬝ᵥ (Λ *ᵥ Sum.elim (0 : n_h → ℝ) v) - ρ * (v ⬝ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, sum_elim_dotProduct]
      simp
    linarith
  have hΛ12 : ∀ (u : n_h → ℝ) (v : n_f → ℝ),
      Sum.elim u (0 : n_f → ℝ) ⬝ᵥ (Λ *ᵥ Sum.elim (0 : n_h → ℝ) v) = 0 := by
    intro u v
    have hnull := posSemidef_dotProduct_mulVec_eq_zero_of_quad_eq_zero hΛρ (hquad_zero v)
      (Sum.elim u (0 : n_f → ℝ))
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sum_elim_dotProduct] at hnull
    simpa [dotProduct_zero, zero_dotProduct, add_zero, mul_zero, sub_zero] using hnull
  have hPNG_bilin : ∀ (ξ : n_x → ℝ) (v : n_f → ℝ), ξ ⬝ᵥ ((P * N * G) *ᵥ v) = 0 := by
    intro ξ v
    have hAquad : Sum.elim (0 : n_x → ℝ) v ⬝ᵥ
        ((-(phiMatrix M N G P Q ρ + (gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K)) *ᵥ
          Sum.elim (0 : n_x → ℝ) v) = 0 := by
      rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
        ← gamLamGam_quadForm_eq, Matrix.mulVec_zero, hphi0 v]
      have hsub := hquad_zero v
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, sum_elim_dotProduct] at hsub
      simp at hsub
      linarith
    have hAnull := posSemidef_dotProduct_mulVec_eq_zero_of_quad_eq_zero hPhiGam hAquad
      (Sum.elim ξ (0 : n_f → ℝ))
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add] at hAnull
    have hphi_cross : Sum.elim ξ (0 : n_f → ℝ) ⬝ᵥ
        (phiMatrix M N G P Q ρ *ᵥ Sum.elim (0 : n_x → ℝ) v) = ξ ⬝ᵥ ((P * N * G) *ᵥ v) := by
      rw [phiMatrix_def, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]
      simp
    have hgam_cross : Sum.elim ξ (0 : n_f → ℝ) ⬝ᵥ
        (((gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) *ᵥ Sum.elim (0 : n_x → ℝ) v) = 0 := by
      calc
        Sum.elim ξ (0 : n_f → ℝ) ⬝ᵥ
            (((gammaMatrix H C K)ᵀ * Λ * gammaMatrix H C K) *ᵥ Sum.elim (0 : n_x → ℝ) v) =
          (Sum.elim ξ (0 : n_f → ℝ) ᵥ* (gammaMatrix H C K)ᵀ) ⬝ᵥ
            (Λ *ᵥ (gammaMatrix H C K *ᵥ Sum.elim (0 : n_x → ℝ) v)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
        _ = (gammaMatrix H C K *ᵥ Sum.elim ξ (0 : n_f → ℝ)) ⬝ᵥ
            (Λ *ᵥ (gammaMatrix H C K *ᵥ Sum.elim (0 : n_x → ℝ) v)) := by
          rw [Matrix.vecMul_transpose]
        _ = Sum.elim ((H - K * C) *ᵥ ξ) (0 : n_f → ℝ) ⬝ᵥ
            (Λ *ᵥ Sum.elim (0 : n_h → ℝ) v) := by
          rw [gammaMatrix_mulVec_sum_elim, gammaMatrix_mulVec_sum_elim, Matrix.mulVec_zero]
        _ = 0 := hΛ12 ((H - K * C) *ᵥ ξ) v
    rw [hphi_cross, hgam_cross, add_zero, neg_eq_zero] at hAnull
    exact hAnull
  have hPNG : P * (N * G) = 0 := by
    ext i j
    have hij := hPNG_bilin (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.mul_assoc] at hij
    simpa [Matrix.mulVec_single, dotProduct_single] using hij
  have hPunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  calc
    N * G = P⁻¹ * (P * (N * G)) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPunit, Matrix.one_mul]
    _ = P⁻¹ * (0 : Matrix n_x n_f ℝ) := by rw [hPNG]
    _ = 0 := Matrix.mul_zero P⁻¹

/-- **Source Erratum 4 (Structural necessity $N G = 0$ for the boxed LMI \eqref{eq:LMI_general})**:
any feasible solution of the boxed LMI \eqref{eq:LMI_general} with $P > 0$, $\Lambda > 0$,
and $\rho > 0$ necessarily satisfies $N G = 0$. -/
theorem observerMatrixN_mul_eq_zero_of_parameterFree_boxed_lmi [Fintype n_x]
    [Fintype n_y] [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {M N P Q : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {K : Matrix n_h n_y ℝ}
    {Λ : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hΛ : Λ.PosDef) (hρ : 0 < ρ)
    (hLMI₁ : (-Matrix.fromBlocks (phiMatrix M N G P Q ρ) (gammaMatrix H C K)ᵀ
      (gammaMatrix H C K) (-Λ⁻¹)).PosSemidef)
    (hLMI₂ : (ρ⁻¹ • (1 : Matrix (n_h ⊕ n_f) (n_h ⊕ n_f) ℝ) - Λ⁻¹).PosSemidef) :
    N * G = 0 := by
  obtain ⟨hPhiGam, hΛρ⟩ := (parameterFree_boxed_lmi_iff hΛ hρ).mp ⟨hLMI₁, hLMI₂⟩
  exact observerMatrixN_mul_eq_zero_of_parameterFree hP hPhiGam hΛρ

end SourceErrataSection5

end Papers.arxiv_2304_03687
