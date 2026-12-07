module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2303_08431.Defs

/-!
# Lyapunov, Bellman, Policy-Gradient, and Landscape Constants

This module defines the closed-loop discrete Lyapunov solution `P_K1`, nonlinear residual value
function `G_K` and its Riesz gradient `gradG_K`, state-action value `Q_K` and advantage
`advantage_K`, policy-gradient matrices `E_K`, `SigmaPsiPsi`, `SigmaGPsi`, and the explicit
regularity and sample-complexity constants `C_P`, `L_G`, `C_E`, `C_1`, `C_2`, and `C_max` from
Sections 4 and 6 of `arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.P_K1`, `F12_K`, `F21_K`, `F22_K`, `gStage`, `G_K`, `gradG_K`:
  Lyapunov matrix and nonlinear residual value function.
* `Papers.arxiv_2303_08431.Q_K`, `advantage_K`: state-action value and
  advantage function.
* `Papers.arxiv_2303_08431.E_K`, `SigmaPsiPsi`, `SigmaGPsi`, `SigmaGx`: policy-gradient
  operators and discounted state-feature moment matrices.
* `Papers.arxiv_2303_08431.C_P`, `L_G`, `C_E`, `C_1`, `C_2`, `C_max`: explicit analytical
  constants.

## Source correspondence

* `arxiv.tex`, Equations `\label{eq:def-Ek}`, and
  `\label{eq:C_max}`, `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Lyapunov Matrix and Residual Value Function -/

/-- Solution `P_{K₁}` to the closed-loop Lyapunov equation
`(A - B K₁)ᵀ P (A - B K₁) - P + Q + K₁ᵀ R K₁ = 0`, defined via the discrete
Stein series. -/
def P_K1 {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K₁ : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.steinSeries (A - B * K₁) (Q + K₁ᵀ * R * K₁)

theorem P_K1_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K₁ : Matrix (Fin p) (Fin n) ℝ) :
    P_K1 A B Q R K₁ = Matrix.steinSeries (A - B * K₁) (Q + K₁ᵀ * R * K₁) := by
  rfl

/-- Cross-coupling matrix `F_K^{12} = K₁ᵀ R K₂ + (A - B K₁)ᵀ P_{K₁} (C - B K₂)`
(`arxiv.tex:1018`). -/
def F12_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  (k1 K)ᵀ * R * k2 K + (A - B * k1 K)ᵀ * P_K1 A B Q R (k1 K) * (C - B * k2 K)

theorem F12_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    F12_K A B C Q R K =
      (k1 K)ᵀ * R * k2 K + (A - B * k1 K)ᵀ * P_K1 A B Q R (k1 K) * (C - B * k2 K) := by
  rfl

/-- Transposed cross-coupling matrix `F_K^{21} = (F_K^{12})ᵀ` (`arxiv.tex:1018`). -/
def F21_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  (F12_K A B C Q R K)ᵀ

theorem F21_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    F21_K A B C Q R K = (F12_K A B C Q R K)ᵀ := by
  rfl

/-- Kernel-quadratic coupling matrix `F_K^{22} = K₂ᵀ R K₂ + (C - B K₂)ᵀ P_{K₁} (C - B K₂)`
(`arxiv.tex:1019`). -/
def F22_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (k2 K)ᵀ * R * k2 K + (C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (C - B * k2 K)

theorem F22_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    F22_K A B C Q R K =
      (k2 K)ᵀ * R * k2 K + (C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K) * (C - B * k2 K) := by
  rfl

/-- Per-step nonlinear residual cost `φ(x)ᵀ F_K^{22} φ(x) + 2 xᵀ F_K^{12} φ(x)`
(`arxiv.tex:864-865`). -/
def gStage {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪φ x, (F22_K A B C Q R K).toEuclideanLin (φ x)⟫_ℝ +
    2 * ⟪x, (F12_K A B C Q R K).toEuclideanLin (φ x)⟫_ℝ

theorem gStage_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gStage A B C Q R φ K x =
      ⟪φ x, (F22_K A B C Q R K).toEuclideanLin (φ x)⟫_ℝ +
        2 * ⟪x, (F12_K A B C Q R K).toEuclideanLin (φ x)⟫_ℝ := by
  rfl

/-- Nonlinear residual value function `G_K(x)` (`\label{eq:G_K}`, `arxiv.tex:549-550`). -/
def G_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' t : ℕ, gStage A B C Q R φ K (traj A B C φ K x₀ t)

theorem G_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    G_K A B C Q R φ K x₀ = ∑' t : ℕ, gStage A B C Q R φ K (traj A B C φ K x₀ t) := by
  rfl

/-- Euclidean Riesz gradient `∇G_K(x) ∈ ℝ^n` representing `fderiv ℝ (G_K A B C Q R φ K) x`. -/
def gradG_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (G_K A B C Q R φ K) x)

theorem gradG_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradG_K A B C Q R φ K x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (G_K A B C Q R φ K) x) := by
  rfl

@[simp]
theorem inner_gradG_K_eq_fderiv {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪gradG_K A B C Q R φ K x, v⟫_ℝ = fderiv ℝ (G_K A B C Q R φ K) x v := by
  rw [gradG_K_def, InnerProductSpace.toDual_symm_apply]

/-! ### 2. State-Action Value, Advantage, and Policy-Gradient Matrices -/

/-- State-action value function `Q_K(x, u) = xᵀ Q x + uᵀ R u + V_K(A x + C φ(x) + B u)`. -/
def Q_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin p)) : ℝ :=
  stageCost Q R x u +
    valFun A B C Q R φ K (A.toEuclideanLin x + C.toEuclideanLin (φ x) + B.toEuclideanLin u)

theorem Q_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin p)) :
    Q_K A B C Q R φ K x u = stageCost Q R x u +
      valFun A B C Q R φ K (A.toEuclideanLin x + C.toEuclideanLin (φ x) + B.toEuclideanLin u) := by
  rfl

/-- Advantage function `A_K(x, u) = Q_K(x, u) - V_K(x)` (`arxiv.tex:930`). -/
def advantage_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Q_K A B C Q R φ K x u - valFun A B C Q R φ K x

theorem advantage_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin p)) :
    advantage_K A B C Q R φ K x u = Q_K A B C Q R φ K x u - valFun A B C Q R φ K x := by
  rfl

/-- Natural policy-gradient factor `E_K = R K - Bᵀ P_{K₁} (H - B K)`. -/
def E_K {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  R * K - Bᵀ * P_K1 A B Q R (k1 K) * (Hmat A C - B * K)

theorem E_K_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    E_K A B C Q R K = R * K - Bᵀ * P_K1 A B Q R (k1 K) * (Hmat A C - B * K) := by
  rfl

/-- State-feature correlation matrix `Σ_K^{ψψ} = 𝔼[∑_{t=0}^∞ ψ(x_t) ψ(x_t)ᵀ]`. -/
def SigmaPsiPsi {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
  ∫ x₀, (∑' t : ℕ,
    Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
      (psi φ (traj A B C φ K x₀ t)).ofLp) ∂μ₀

theorem SigmaPsiPsi_def {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaPsiPsi μ₀ A B C φ K = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
        (psi φ (traj A B C φ K x₀ t)).ofLp) ∂μ₀ := by
  rfl

/-- Residual-gradient correlation matrix `Σ_K^{Gψ} = 𝔼[∑_{t=0}^∞ ∇G_K(x_{t+1}) ψ(x_t)ᵀ]`. -/
def SigmaGPsi {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin n) (Fin n ⊕ Fin d) ℝ :=
  ∫ x₀, (∑' t : ℕ,
    Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
      (psi φ (traj A B C φ K_eval x₀ t)).ofLp) ∂μ₀

theorem SigmaGPsi_def {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaGPsi μ₀ A B C Q R φ K K_eval = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K_eval x₀ t)).ofLp) ∂μ₀ := by
  rfl

/-- State-only residual-gradient correlation matrix `𝔼[∑_{t=0}^∞ ∇G_K(x_{t+1}') (x_t')ᵀ]`
appearing in `\label{eq:C1,C2,CE}` (`arxiv.tex:1148`). -/
def SigmaGx {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ x₀, (∑' t : ℕ,
    Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
      (traj A B C φ K_eval x₀ t).ofLp) ∂μ₀

theorem SigmaGx_def {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaGx μ₀ A B C Q R φ K K_eval = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (traj A B C φ K_eval x₀ t).ofLp) ∂μ₀ := by
  rfl

/-! ### 3. Analytical Constants (`C_P`, `L_G`, `C_E`, `C_1`, `C_2`, `C_max`) -/

/-- Upper bound `C_P = 2 c₁^2 (1 + Γ)^2 / (1 - ρ₁)` on `‖P_{K₁}‖₂`. -/
def C_P (c₁ ρ₁ Γ : ℝ) : ℝ :=
  2 * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁)

theorem C_P_def (c₁ ρ₁ Γ : ℝ) :
    C_P c₁ ρ₁ Γ = 2 * c₁ ^ 2 * (1 + Γ) ^ 2 / (1 - ρ₁) := by
  rfl

/-- Local gradient-Lipschitz constant `L` of `∇G_K` (`\label{eq:L}`, `arxiv.tex:568`). -/
def L_G (c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ) : ℝ :=
  let c := 2 * c₁
  let ρ := (ρ₁ + 1) / 2
  let D := (c₁ + c₂) * c ^ 2 * D₀
  5 * c₂ * c ^ 5 * (1 + Γ) ^ 4 / (16 * (1 - ρ) ^ 2) * ℓ +
    3 * D * c₂ ^ 2 * c ^ 6 * (1 + Γ) ^ 2 / (16 * (1 - ρ) ^ 3) * ℓ'

theorem L_G_def (c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ) :
    L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' =
      5 * c₂ * (2 * c₁) ^ 5 * (1 + Γ) ^ 4 / (16 * (1 - (ρ₁ + 1) / 2) ^ 2) * ℓ +
        3 * ((c₁ + c₂) * (2 * c₁) ^ 2 * D₀) * c₂ ^ 2 * (2 * c₁) ^ 6 * (1 + Γ) ^ 2 /
          (16 * (1 - (ρ₁ + 1) / 2) ^ 3) * ℓ' := by
  rfl

/-- Perturbation constant `C_E = 3 (c₁ + c₂) Γ^4 c^3 / (1 - ρ)^2`. -/
def C_E (c₁ ρ₁ c₂ Γ : ℝ) : ℝ :=
  let c := 2 * c₁
  let ρ := (ρ₁ + 1) / 2
  3 * (c₁ + c₂) * Γ ^ 4 * c ^ 3 / (1 - ρ) ^ 2

theorem C_E_def (c₁ ρ₁ c₂ Γ : ℝ) :
    C_E c₁ ρ₁ c₂ Γ = 3 * (c₁ + c₂) * Γ ^ 4 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2 := by
  rfl

/-- Covariance Lipschitz constant `C_1 = 4 c^3 Γ D₀^2 / (1 - ρ)^2`. -/
def C_1 (c₁ ρ₁ Γ D₀ : ℝ) : ℝ :=
  let c := 2 * c₁
  let ρ := (ρ₁ + 1) / 2
  4 * c ^ 3 * Γ * D₀ ^ 2 / (1 - ρ) ^ 2

theorem C_1_def (c₁ ρ₁ Γ D₀ : ℝ) :
    C_1 c₁ ρ₁ Γ D₀ = 4 * (2 * c₁) ^ 3 * Γ * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ^ 2 := by
  rfl

/-- Residual-gradient cross-covariance Lipschitz constant `C_2 = L * C_1 / 2`. -/
def C_2 (c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ) : ℝ :=
  L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀ / 2

theorem C_2_def (c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' : ℝ) :
    C_2 c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' = L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀ / 2 := by
  rfl

/-- Rollout cost upper bound `C_max = 24 (1 + Γ)^2 c₁^2 D₀^2 / (1 - ρ₁)`
(`\label{eq:C_max}`, `arxiv.tex:683, 1248`). -/
def C_max (c₁ ρ₁ Γ D₀ : ℝ) : ℝ :=
  24 * (1 + Γ) ^ 2 * c₁ ^ 2 * D₀ ^ 2 / (1 - ρ₁)

theorem C_max_def (c₁ ρ₁ Γ D₀ : ℝ) :
    C_max c₁ ρ₁ Γ D₀ = 24 * (1 + Γ) ^ 2 * c₁ ^ 2 * D₀ ^ 2 / (1 - ρ₁) := by
  rfl

end Papers.arxiv_2303_08431

end
end
