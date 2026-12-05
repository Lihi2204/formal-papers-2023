module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2307_07039.InfiniteHorizon

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Data-Driven Q-Learning Control for Linear Quadratic Tracking

Formalization of Section 5 (Data-driven Q-Learning Control: Q-function kernel matrix, greedy policy
minimization, discounted Q-Bellman identity, and Kronecker/symmetric degrees of freedom) of
E. Zavrakli, A. Parnell, A. Dickson, and S. Dey, *Data-driven Linear Quadratic Tracking based
Temperature Control of a Big Area Additive Manufacturing System* (`arXiv:2307.07039`,
`main.tex` lines 252–325; Algorithm 3 and convergence are
formalized in `Papers.arxiv_2307_07039.QLearningIter`):

1. **Q-function, symmetric kernel matrix, Schur complement, and greedy policy minimization**:
   quadratic kernel representation, gain/Riccati–Schur bridges, completion of squares, Fréchet
   stationarity (`∂Q/∂u = 0`), discounted Q-Bellman equation, and undiscounted counterexample.
2. **Kronecker vectorization identity and symmetric-matrix degrees of freedom**:
   `(Zᵀ ⊗ Zᵀ) vec(H) = Zᵀ H Z`, order-free `Sym2` linear equivalence for
   `Matrix.symmMatrixSubmodule`, exact `(2n + m)(2n + m + 1) / 2` dimension, and BAAM
   specialization (`19` and `190`).

## Main declarations

- `Papers.arxiv_2307_07039.lqtStateActionVec`, `Papers.arxiv_2307_07039.lqtKernelMat`,
  `Papers.arxiv_2307_07039.isSymm_lqtKernelMat`,
  `Papers.arxiv_2307_07039.posSemidef_lqtKernelMat`,
  `Papers.arxiv_2307_07039.posDef_lqtKernelMat`, `Papers.arxiv_2307_07039.lqtQFunction`,
  `Papers.arxiv_2307_07039.dotProduct_lqtKernelMat_mulVec`,
  `Papers.arxiv_2307_07039.lqtQFunction_eq_half_dotProduct_lqtKernelMat`.
- `Papers.arxiv_2307_07039.kernelGain`, `Papers.arxiv_2307_07039.kernelSchurComplement`,
  `Papers.arxiv_2307_07039.kernelGain_lqtKernelMat`,
  `Papers.arxiv_2307_07039.kernelSchurComplement_lqtKernelMat`,
  `Papers.arxiv_2307_07039.dotProduct_kernel_completion_of_squares`,
  `Papers.arxiv_2307_07039.dotProduct_kernel_greedy_eq`,
  `Papers.arxiv_2307_07039.le_half_dotProduct_kernel`,
  `Papers.arxiv_2307_07039.half_dotProduct_kernel_eq_iff`,
  `Papers.arxiv_2307_07039.fderiv_half_dotProduct_kernel_eq_zero_iff`,
  `Papers.arxiv_2307_07039.qBellman_discounted_eq`,
  `Papers.arxiv_2307_07039.exists_qBellman_undiscounted_counterexample`.
- `Papers.arxiv_2307_07039.kroneckerQuadVec`,
  `Papers.arxiv_2307_07039.replicateRow_kronecker_mulVec_vec`,
  `Papers.arxiv_2307_07039.kroneckerQuadVec_dotProduct_vec`,
  `Papers.arxiv_2307_07039.qBellman_kronecker_vec_eq`,
  `Papers.arxiv_2307_07039.symmMatrixSym2LinearEquiv`,
  `Papers.arxiv_2307_07039.finrank_symmMatrixSubmodule_of_fintype`,
  `Papers.arxiv_2307_07039.finrank_symmMatrixSubmodule_lqtStateAction`,
  `Papers.arxiv_2307_07039.lqtStateAction_dim_and_not_rect`,
  `Papers.arxiv_2307_07039.card_baamStateActionIndex`,
  `Papers.arxiv_2307_07039.finrank_symmMatrixSubmodule_baam`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2307.07039`, lines 252–325):
- `\label{section q-learning}`, `\label{q_func_bellman}` (lines
  257–295): `Papers.arxiv_2307_07039.lqtStateActionVec`, `Papers.arxiv_2307_07039.lqtKernelMat`,
  `Papers.arxiv_2307_07039.isSymm_lqtKernelMat`,
  `Papers.arxiv_2307_07039.posSemidef_lqtKernelMat`,
  `Papers.arxiv_2307_07039.posDef_lqtKernelMat`, `Papers.arxiv_2307_07039.lqtQFunction`,
  `Papers.arxiv_2307_07039.dotProduct_lqtKernelMat_mulVec`,
  `Papers.arxiv_2307_07039.lqtQFunction_eq_half_dotProduct_lqtKernelMat`,
  `Papers.arxiv_2307_07039.kernelGain`, `Papers.arxiv_2307_07039.kernelSchurComplement`,
  `Papers.arxiv_2307_07039.kernelGain_lqtKernelMat`,
  `Papers.arxiv_2307_07039.kernelSchurComplement_lqtKernelMat`,
  `Papers.arxiv_2307_07039.dotProduct_kernel_completion_of_squares`,
  `Papers.arxiv_2307_07039.dotProduct_kernel_greedy_eq`,
  `Papers.arxiv_2307_07039.le_half_dotProduct_kernel`,
  `Papers.arxiv_2307_07039.half_dotProduct_kernel_eq_iff`,
  `Papers.arxiv_2307_07039.fderiv_half_dotProduct_kernel_eq_zero_iff`.
- `\label{final_bellman}`, `\label{final_value_func}` (lines 296–305):
  `Papers.arxiv_2307_07039.qBellman_discounted_eq`,
  `Papers.arxiv_2307_07039.exists_qBellman_undiscounted_counterexample`,
  `Papers.arxiv_2307_07039.kroneckerQuadVec`,
  `Papers.arxiv_2307_07039.replicateRow_kronecker_mulVec_vec`,
  `Papers.arxiv_2307_07039.kroneckerQuadVec_dotProduct_vec`,
  `Papers.arxiv_2307_07039.qBellman_kronecker_vec_eq`.
- `\label{policy_eval_state}`, `\label{alg_ql_state}` (lines 306–325):
  `Papers.arxiv_2307_07039.symmMatrixSym2LinearEquiv`,
  `Papers.arxiv_2307_07039.finrank_symmMatrixSubmodule_of_fintype`,
  `Papers.arxiv_2307_07039.finrank_symmMatrixSubmodule_lqtStateAction`,
  `Papers.arxiv_2307_07039.lqtStateAction_dim_and_not_rect`,
  `Papers.arxiv_2307_07039.card_baamStateActionIndex`,
  `Papers.arxiv_2307_07039.finrank_symmMatrixSubmodule_baam`.

## Formalization Notes

- **Omitted discount factor `γ` in the Q-Bellman identity (`\label{final_bellman}`, line 298)**:
  the display `Z^T(t) H Z(t) = X^T(t) Q_1 X(t) + u^T(t) R u(t) + Z^T(t+1) H Z(t+1)` omits `γ`
  before `Z^T(t+1) H Z(t+1)` (restored on lines 302–303).
  `Papers.arxiv_2307_07039.exists_qBellman_undiscounted_counterexample` exhibits a scalar-zone
  augmented LQT system (`A = B = F = Q = R = 1`, `γ = 2 / 3`) satisfying all standing assumptions
  where the undiscounted identity fails along the optimal greedy policy, while
  `Papers.arxiv_2307_07039.qBellman_discounted_eq` proves the repaired discounted identity.
- **Matrix dimensions of `H` in prose (line 319)**: the prose describes `H` as an
  `(2n + m) × (2n + m + 1)` symmetric matrix before stating `(2n + m)(2n + m + 1) / 2` degrees of
  freedom; `H` is `(2n + m) × (2n + m)` (matching `H^0 = I_19` for `n = 6, m = 7` on lines 452 and
  469), whose symmetric subspace has dimension `(2n + m)(2n + m + 1) / 2`
  (`Papers.arxiv_2307_07039.lqtStateAction_dim_and_not_rect`).
-/

@[expose] public section

namespace Papers.arxiv_2307_07039

open Matrix
open scoped Matrix Kronecker

section PrivateHelpers
private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (h : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x
private lemma posDef_of_isSymm_of_forall_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (h : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) : S.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by simpa using h x hx
private lemma posSemidef_quad_nonneg {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v
private lemma posDef_quad_eq_zero_iff {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (v : ι → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hS.mulVec_injective
    (by simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩
private lemma isSymm_transpose_mul_mul {d m : Type*} [Fintype d] (M : Matrix d m ℝ)
    {S : Matrix d d ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
private lemma dotProduct_transpose_mul_mul_mulVec' {d d₁ d₂ : Type*}
    [Fintype d] [Fintype d₁] [Fintype d₂]
    (M : Matrix d d₁ ℝ) (P : Matrix d d ℝ) (N : Matrix d d₂ ℝ) (v : d₁ → ℝ) (w : d₂ → ℝ) :
    v ⬝ᵥ ((Mᵀ * P * N) *ᵥ w) = (M *ᵥ v) ⬝ᵥ (P *ᵥ (N *ᵥ w)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec v Mᵀ (P *ᵥ (N *ᵥ w)), vecMul_transpose]
private lemma sumElim_dotProduct_sumElim {d m : Type*} [Fintype d] [Fintype m]
    (x₁ x₂ : d → ℝ) (u₁ u₂ : m → ℝ) :
    Sum.elim x₁ u₁ ⬝ᵥ Sum.elim x₂ u₂ = x₁ ⬝ᵥ x₂ + u₁ ⬝ᵥ u₂ := by simp [dotProduct]
private lemma isSymm_toBlocks_of_isSymm {d m : Type*} {H : Matrix (d ⊕ m) (d ⊕ m) ℝ}
    (hH : H.IsSymm) :
    H.toBlocks₁₁.IsSymm ∧ H.toBlocks₂₂.IsSymm ∧
      H.toBlocks₁₂ᵀ = H.toBlocks₂₁ ∧ H.toBlocks₂₁ᵀ = H.toBlocks₁₂ := by
  have hfb : (fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂).IsSymm := by
    rwa [fromBlocks_toBlocks]
  rw [IsSymm, fromBlocks_transpose, fromBlocks_inj] at hfb
  exact ⟨hfb.1, hfb.2.2.2, hfb.2.2.1, hfb.2.1⟩
end PrivateHelpers

/-! ### Section 1: Q-Function, Kernel Matrix, Schur Complement, and Q-Bellman Equation -/

section KernelAndQFunction
variable {d m : Type*}

/-- Augmented state-action vector $Z(t) = \begin{bmatrix} X(t) \\ u(t) \end{bmatrix}$ on `d ⊕ m`. -/
def lqtStateActionVec (X : d → ℝ) (u : m → ℝ) : d ⊕ m → ℝ := Sum.elim X u

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtStateActionVec`. -/
theorem lqtStateActionVec_def (X : d → ℝ) (u : m → ℝ) : lqtStateActionVec X u = Sum.elim X u := rfl

@[simp, grind =] lemma lqtStateActionVec_inl (X : d → ℝ) (u : m → ℝ) (i : d) :
    lqtStateActionVec X u (Sum.inl i) = X i := rfl
@[simp, grind =] lemma lqtStateActionVec_inr (X : d → ℝ) (u : m → ℝ) (j : m) :
    lqtStateActionVec X u (Sum.inr j) = u j := rfl

section KernelBasic
variable [Fintype d] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
  (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ)

/-- Block Q-function kernel matrix
$H = \begin{bmatrix} Q_1 + \gamma T^\top P T & \gamma T^\top P B_1 \\
\gamma B_1^\top P T & R + \gamma B_1^\top P B_1 \end{bmatrix}$ on `d ⊕ m`. -/
def lqtKernelMat : Matrix (d ⊕ m) (d ⊕ m) ℝ :=
  fromBlocks (Q₁ + γ • (Tᵀ * P * T)) (γ • (Tᵀ * P * B₁))
    (γ • (B₁ᵀ * P * T)) (R + γ • (B₁ᵀ * P * B₁))

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtKernelMat`. -/
theorem lqtKernelMat_def : lqtKernelMat T B₁ Q₁ R γ P =
    fromBlocks (Q₁ + γ • (Tᵀ * P * T)) (γ • (Tᵀ * P * B₁))
      (γ • (B₁ᵀ * P * T)) (R + γ • (B₁ᵀ * P * B₁)) := rfl

@[simp, grind =] lemma toBlocks₁₁_lqtKernelMat :
    (lqtKernelMat T B₁ Q₁ R γ P).toBlocks₁₁ = Q₁ + γ • (Tᵀ * P * T) := rfl
@[simp, grind =] lemma toBlocks₁₂_lqtKernelMat :
    (lqtKernelMat T B₁ Q₁ R γ P).toBlocks₁₂ = γ • (Tᵀ * P * B₁) := rfl
@[simp, grind =] lemma toBlocks₂₁_lqtKernelMat :
    (lqtKernelMat T B₁ Q₁ R γ P).toBlocks₂₁ = γ • (B₁ᵀ * P * T) := rfl
@[simp, grind =] lemma toBlocks₂₂_lqtKernelMat :
    (lqtKernelMat T B₁ Q₁ R γ P).toBlocks₂₂ = discControlHessian B₁ R γ P := by
  rw [lqtKernelMat_def, toBlocks_fromBlocks₂₂, discControlHessian_def]

/-- Discounted LQT state-action Q-function
$Q(X, u) = \frac{1}{2}\bigl(X^\top Q_1 X + u^\top R u +
\gamma (T X + B_1 u)^\top P (T X + B_1 u)\bigr)$. -/
noncomputable def lqtQFunction [Fintype m] (X : d → ℝ) (u : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) +
    γ * ((T *ᵥ X + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ u))))

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtQFunction`. -/
theorem lqtQFunction_def [Fintype m] (X : d → ℝ) (u : m → ℝ) :
    lqtQFunction T B₁ Q₁ R γ P X u = (1 / 2 : ℝ) * (X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) +
      γ * ((T *ᵥ X + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ u)))) := rfl

/-- Exact quadratic-form expansion of `lqtKernelMat` on `Sum.elim X u`. -/
theorem dotProduct_lqtKernelMat_mulVec [Fintype m] (X : d → ℝ) (u : m → ℝ) :
    Sum.elim X u ⬝ᵥ (lqtKernelMat T B₁ Q₁ R γ P *ᵥ Sum.elim X u) =
      X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) +
        γ * ((T *ᵥ X + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ u))) := by
  rw [lqtKernelMat_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mul_mul_mulVec', mulVec_add, add_dotProduct]
  ring

/-- **Quadratic kernel representation of the Q-function**. -/
theorem lqtQFunction_eq_half_dotProduct_lqtKernelMat [Fintype m] (X : d → ℝ) (u : m → ℝ) :
    lqtQFunction T B₁ Q₁ R γ P X u =
      (1 / 2 : ℝ) * (Sum.elim X u ⬝ᵥ (lqtKernelMat T B₁ Q₁ R γ P *ᵥ Sum.elim X u)) := by
  rw [lqtQFunction_def, dotProduct_lqtKernelMat_mulVec]

/-- Quadratic representation of `lqtQFunction` in terms of `Z = lqtStateActionVec X u`. -/
theorem lqtQFunction_eq_lqtStateActionVec [Fintype m] (X : d → ℝ) (u : m → ℝ) :
    lqtQFunction T B₁ Q₁ R γ P X u = (1 / 2 : ℝ) *
      (lqtStateActionVec X u ⬝ᵥ (lqtKernelMat T B₁ Q₁ R γ P *ᵥ lqtStateActionVec X u)) :=
  lqtQFunction_eq_half_dotProduct_lqtKernelMat T B₁ Q₁ R γ P X u
end KernelBasic

variable [Fintype d]

/-- `lqtKernelMat` is symmetric whenever `Q₁`, `R`, and `P` are symmetric. -/
theorem isSymm_lqtKernelMat (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} (γ : ℝ) {P : Matrix d d ℝ}
    (hQ₁ : Q₁.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) :
    (lqtKernelMat T B₁ Q₁ R γ P).IsSymm := by
  rw [lqtKernelMat_def, IsSymm, fromBlocks_transpose, fromBlocks_inj]
  refine ⟨(hQ₁.add ((isSymm_transpose_mul_mul T hP).smul γ)).eq, ?_, ?_,
    (hR.add ((isSymm_transpose_mul_mul B₁ hP).smul γ)).eq⟩ <;>
    rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `lqtKernelMat` under `0 ≤ γ`, `Q₁.PosSemidef`, `R.PosSemidef`,
and `P.PosSemidef`. -/
theorem posSemidef_lqtKernelMat [Finite m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix d d ℝ}
    (hγ : 0 ≤ γ) (hQ₁ : Q₁.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef) :
    (lqtKernelMat T B₁ Q₁ R γ P).PosSemidef := by
  have := Fintype.ofFinite m
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (isSymm_lqtKernelMat T B₁ γ hQ₁.isHermitian.isSymm hR.isHermitian.isSymm hP.isHermitian.isSymm)
    fun z ↦ ?_
  rw [← Sum.elim_comp_inl_inr z, dotProduct_lqtKernelMat_mulVec]
  exact add_nonneg (add_nonneg (posSemidef_quad_nonneg hQ₁ _) (posSemidef_quad_nonneg hR _))
    (mul_nonneg hγ (posSemidef_quad_nonneg hP _))

/-- Strict positive definiteness of `lqtKernelMat` under `0 ≤ γ`, `Q₁.PosDef`, `R.PosDef`, and
`P.PosSemidef`. -/
theorem posDef_lqtKernelMat [Finite m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix d d ℝ}
    (hγ : 0 ≤ γ) (hQ₁ : Q₁.PosDef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (lqtKernelMat T B₁ Q₁ R γ P).PosDef := by
  have := Fintype.ofFinite m
  refine posDef_of_isSymm_of_forall_dotProduct_mulVec_pos
    (isSymm_lqtKernelMat T B₁ γ hQ₁.isHermitian.isSymm hR.isHermitian.isSymm hP.isHermitian.isSymm)
    fun z hz ↦ ?_
  rw [← Sum.elim_comp_inl_inr z, dotProduct_lqtKernelMat_mulVec]
  have hthird := mul_nonneg hγ (posSemidef_quad_nonneg hP
    (T *ᵥ (z ∘ Sum.inl) + B₁ *ᵥ (z ∘ Sum.inr)))
  by_cases hX : z ∘ Sum.inl = 0
  · have hu : z ∘ Sum.inr ≠ 0 := fun hu ↦ hz (by
      rw [← Sum.elim_comp_inl_inr z, hX, hu, Sum.elim_zero_zero])
    have hu_pos : 0 < (z ∘ Sum.inr) ⬝ᵥ (R *ᵥ (z ∘ Sum.inr)) := by
      simpa using hR.dotProduct_mulVec_pos hu
    linarith [posSemidef_quad_nonneg hQ₁.posSemidef (z ∘ Sum.inl)]
  · have hX_pos : 0 < (z ∘ Sum.inl) ⬝ᵥ (Q₁ *ᵥ (z ∘ Sum.inl)) := by
      simpa using hQ₁.dotProduct_mulVec_pos hX
    linarith [posSemidef_quad_nonneg hR.posSemidef (z ∘ Sum.inr)]
end KernelAndQFunction

section GreedyMinimizationAndBellman
variable {d m : Type*} [Fintype m]

/-- Block-kernel feedback gain extractor $K(H) = H_{uu}^{-1} H_{uX}$ on `d ⊕ m`. -/
noncomputable def kernelGain [DecidableEq m] (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) : Matrix m d ℝ :=
  H.toBlocks₂₂⁻¹ * H.toBlocks₂₁

/-- Definitional formula for `Papers.arxiv_2307_07039.kernelGain`. -/
theorem kernelGain_def [DecidableEq m] (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    kernelGain H = H.toBlocks₂₂⁻¹ * H.toBlocks₂₁ := rfl

@[simp, grind =] lemma kernelGain_apply [DecidableEq m] (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) (i : m)
    (j : d) : kernelGain H i j = (H.toBlocks₂₂⁻¹ * H.toBlocks₂₁) i j := rfl

/-- Upper-left Schur complement $S(H) = H_{XX} - H_{Xu} H_{uu}^{-1} H_{uX}$ of `H` on `d ⊕ m`. -/
noncomputable def kernelSchurComplement [DecidableEq m] (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    Matrix d d ℝ := H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₂₁

/-- Definitional formula for `Papers.arxiv_2307_07039.kernelSchurComplement`. -/
theorem kernelSchurComplement_def [DecidableEq m] (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    kernelSchurComplement H = H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₂₁ := rfl

@[simp, grind =] lemma kernelSchurComplement_apply [DecidableEq m] (H : Matrix (d ⊕ m) (d ⊕ m) ℝ)
    (i j : d) : kernelSchurComplement H i j =
      (H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₂₁) i j := rfl

@[simp] lemma kernelGain_one [DecidableEq d] [DecidableEq m] :
    kernelGain (1 : Matrix (d ⊕ m) (d ⊕ m) ℝ) = 0 := by
  rw [kernelGain_def, ← fromBlocks_one, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁,
    Matrix.mul_zero]

@[simp] lemma kernelSchurComplement_one [DecidableEq d] [DecidableEq m] :
    kernelSchurComplement (1 : Matrix (d ⊕ m) (d ⊕ m) ℝ) = 1 := by
  rw [kernelSchurComplement_def, ← fromBlocks_one, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- Symmetry of `kernelSchurComplement H` when `H` is symmetric. -/
theorem isSymm_kernelSchurComplement [DecidableEq m] {H : Matrix (d ⊕ m) (d ⊕ m) ℝ}
    (hH : H.IsSymm) : (kernelSchurComplement H).IsSymm := by
  obtain ⟨h₁₁, h₂₂, _, h₂₁⟩ := isSymm_toBlocks_of_isSymm hH
  rw [kernelSchurComplement_def, ← h₂₁]
  exact h₁₁.sub (isSymm_transpose_mul_mul H.toBlocks₂₁ h₂₂.inv)

/-- **Gain equivalence**: `kernelGain` of `lqtKernelMat` equals `discLqtGain`. -/
@[simp] theorem kernelGain_lqtKernelMat [Fintype d] [DecidableEq m]
    (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (P : Matrix d d ℝ) :
    kernelGain (lqtKernelMat T B₁ Q₁ R γ P) = discLqtGain T B₁ R γ P := by
  rw [kernelGain_def, toBlocks₂₂_lqtKernelMat, toBlocks₂₁_lqtKernelMat, discLqtGain_def]

/-- **Riccati–Schur bridge**: `kernelSchurComplement` of `lqtKernelMat` equals `discRiccatiStep`. -/
@[simp] theorem kernelSchurComplement_lqtKernelMat [Fintype d] [DecidableEq m]
    (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (P : Matrix d d ℝ) :
    kernelSchurComplement (lqtKernelMat T B₁ Q₁ R γ P) = discRiccatiStep T B₁ Q₁ R γ P := by
  rw [kernelSchurComplement_def, toBlocks₁₁_lqtKernelMat, toBlocks₁₂_lqtKernelMat,
    toBlocks₂₂_lqtKernelMat, toBlocks₂₁_lqtKernelMat, discRiccatiStep_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]

/-- **General Schur-complement completion of squares** for symmetric `H` with invertible `H_uu`. -/
theorem dotProduct_kernel_completion_of_squares [Fintype d] [DecidableEq m]
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.IsSymm) (hH₂₂ : IsUnit H.toBlocks₂₂)
    (X : d → ℝ) (u : m → ℝ) :
    Sum.elim X u ⬝ᵥ (H *ᵥ Sum.elim X u) = X ⬝ᵥ (kernelSchurComplement H *ᵥ X) +
      (u + kernelGain H *ᵥ X) ⬝ᵥ (H.toBlocks₂₂ *ᵥ (u + kernelGain H *ᵥ X)) := by
  obtain ⟨_, h₂₂_symm, h₁₂_tr, _⟩ := isSymm_toBlocks_of_isSymm hH
  let _ : Invertible H.toBlocks₂₂ := hH₂₂.invertible
  have hD : H.toBlocks₂₂.IsHermitian := isHermitian_iff_isSymm.mpr h₂₂_symm
  have hB : H.toBlocks₁₂ᴴ = H.toBlocks₂₁ := by rwa [conjTranspose_eq_transpose_of_trivial]
  have hfb : fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₁₂ᴴ H.toBlocks₂₂ = H := by
    rw [hB, fromBlocks_toBlocks]
  have hschur := schur_complement_eq₂₂ H.toBlocks₁₁ H.toBlocks₁₂ X u hD
  rw [hfb, hB] at hschur
  simp only [star_trivial, ← dotProduct_mulVec] at hschur
  rw [hschur, kernelSchurComplement_def, kernelGain_def, add_comm u, add_comm (X ⬝ᵥ _)]

/-- Evaluating `H` at `u* = -(kernelGain H *ᵥ X)` recovers `X ⬝ᵥ (kernelSchurComplement H *ᵥ X)`. -/
theorem dotProduct_kernel_greedy_eq [Fintype d] [DecidableEq m]
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.IsSymm) (hH₂₂ : IsUnit H.toBlocks₂₂) (X : d → ℝ) :
    Sum.elim X (-(kernelGain H *ᵥ X)) ⬝ᵥ (H *ᵥ Sum.elim X (-(kernelGain H *ᵥ X))) =
      X ⬝ᵥ (kernelSchurComplement H *ᵥ X) := by
  rw [dotProduct_kernel_completion_of_squares hH hH₂₂, neg_add_cancel, mulVec_zero,
    dotProduct_zero, add_zero]

/-- Positive semidefiniteness of `kernelSchurComplement H` when `H.PosSemidef` and
`H.toBlocks₂₂.PosDef`. -/
theorem posSemidef_kernelSchurComplement [Finite d] [DecidableEq m]
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.PosSemidef) (hH₂₂ : H.toBlocks₂₂.PosDef) :
    (kernelSchurComplement H).PosSemidef := by
  have := Fintype.ofFinite d
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (isSymm_kernelSchurComplement hH.isHermitian.isSymm) fun X ↦ ?_
  rw [← dotProduct_kernel_greedy_eq hH.isHermitian.isSymm hH₂₂.isUnit X]
  exact posSemidef_quad_nonneg hH _

/-- **Global minimization of the quadratic Q-function** over `u : m → ℝ`. -/
theorem le_half_dotProduct_kernel [Fintype d] [DecidableEq m]
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.IsSymm) (hH₂₂ : H.toBlocks₂₂.PosDef)
    (X : d → ℝ) (u : m → ℝ) :
    (1 / 2 : ℝ) * (X ⬝ᵥ (kernelSchurComplement H *ᵥ X)) ≤
      (1 / 2 : ℝ) * (Sum.elim X u ⬝ᵥ (H *ᵥ Sum.elim X u)) := by
  rw [dotProduct_kernel_completion_of_squares hH hH₂₂.isUnit]
  linarith [posSemidef_quad_nonneg hH₂₂.posSemidef (u + kernelGain H *ᵥ X)]

/-- **Unique global minimizer of the quadratic Q-function** at `u = -(kernelGain H *ᵥ X)`. -/
theorem half_dotProduct_kernel_eq_iff [Fintype d] [DecidableEq m]
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.IsSymm) (hH₂₂ : H.toBlocks₂₂.PosDef)
    (X : d → ℝ) (u : m → ℝ) :
    (1 / 2 : ℝ) * (Sum.elim X u ⬝ᵥ (H *ᵥ Sum.elim X u)) =
        (1 / 2 : ℝ) * (X ⬝ᵥ (kernelSchurComplement H *ᵥ X)) ↔ u = -(kernelGain H *ᵥ X) := by
  rw [dotProduct_kernel_completion_of_squares hH hH₂₂.isUnit,
    show (1 / 2 : ℝ) * (X ⬝ᵥ (kernelSchurComplement H *ᵥ X) +
        (u + kernelGain H *ᵥ X) ⬝ᵥ (H.toBlocks₂₂ *ᵥ (u + kernelGain H *ᵥ X))) =
      (1 / 2 : ℝ) * (X ⬝ᵥ (kernelSchurComplement H *ᵥ X)) ↔
      (u + kernelGain H *ᵥ X) ⬝ᵥ (H.toBlocks₂₂ *ᵥ (u + kernelGain H *ᵥ X)) = 0 by
      constructor <;> intro h <;> linarith,
    posDef_quad_eq_zero_iff hH₂₂, add_eq_zero_iff_eq_neg]

/-- Explicit Fréchet derivative of `u ↦ (1 / 2) * (Sum.elim X u ⬝ᵥ (H *ᵥ Sum.elim X u))` for
symmetric `H`. -/
theorem hasFDerivAt_half_dotProduct_kernel [Fintype d]
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.IsSymm) (X : d → ℝ) (u : m → ℝ) :
    HasFDerivAt (fun w : m → ℝ ↦ (1 / 2 : ℝ) * (Sum.elim X w ⬝ᵥ (H *ᵥ Sum.elim X w)))
      (∑ i : m, ((H.toBlocks₂₁ *ᵥ X + H.toBlocks₂₂ *ᵥ u) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i) u := by
  let proj := fun i : m ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i
  obtain ⟨_, h₂₂, h₁₂, _⟩ := isSymm_toBlocks_of_isSymm hH
  have hexp : (fun w : m → ℝ ↦ (1 / 2 : ℝ) * (Sum.elim X w ⬝ᵥ (H *ᵥ Sum.elim X w))) =
      fun w : m → ℝ ↦
        (1 / 2 : ℝ) * (X ⬝ᵥ (H.toBlocks₁₁ *ᵥ X)) + ∑ i : m, (H.toBlocks₂₁ *ᵥ X) i * w i +
          (1 / 2 : ℝ) * ∑ i : m, ∑ j : m, w i * (H.toBlocks₂₂ i j * w j) := by
    ext w; conv_lhs => rw [← fromBlocks_toBlocks H, fromBlocks_mulVec]
    have hcross : X ⬝ᵥ (H.toBlocks₁₂ *ᵥ w) = (H.toBlocks₂₁ *ᵥ X) ⬝ᵥ w := by
      rw [← h₁₂, dotProduct_mulVec, ← mulVec_transpose]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
    rw [dotProduct_add, dotProduct_add, hcross, dotProduct_comm w (H.toBlocks₂₁ *ᵥ X)]
    refine Eq.trans (b := (1 / 2 : ℝ) * (X ⬝ᵥ (H.toBlocks₁₁ *ᵥ X)) + (H.toBlocks₂₁ *ᵥ X ⬝ᵥ w) +
      (1 / 2 : ℝ) * (w ⬝ᵥ (H.toBlocks₂₂ *ᵥ w))) (by ring) ?_
    congr 2; simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hexp]
  have hlin : HasFDerivAt (fun w : m → ℝ ↦ ∑ i : m, (H.toBlocks₂₁ *ᵥ X) i * w i)
      (∑ i : m, ((H.toBlocks₂₁ *ᵥ X) i) • proj i) u :=
    HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_apply i u).const_mul ((H.toBlocks₂₁ *ᵥ X) i)
  have hquad : HasFDerivAt (fun w : m → ℝ ↦ ∑ i : m, ∑ j : m, w i * (H.toBlocks₂₂ i j * w j))
      (∑ i : m, ∑ j : m,
        (u i • (H.toBlocks₂₂ i j • proj j) + (H.toBlocks₂₂ i j * u j) • proj i)) u :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_apply i u).mul ((hasFDerivAt_apply j u).const_mul (H.toBlocks₂₂ i j))
  refine (((hasFDerivAt_const _ u).add hlin).add (hquad.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [proj, add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_add,
    smul_eq_mul]
  have hsymm_sum : ∑ i : m, ∑ j : m, u i * (H.toBlocks₂₂ i j * v j) =
      ∑ i : m, ∑ j : m, H.toBlocks₂₂ i j * u j * v i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h₂₂.apply j i]; ring
  simp only [Finset.sum_add_distrib, hsymm_sum, Pi.add_apply, mulVec, dotProduct, add_mul,
    Finset.sum_mul]
  ring

/-- **First-order stationarity (`∂Q/∂u = 0`)**: for symmetric `H` with invertible `H.toBlocks₂₂`,
the Fréchet derivative in `u` vanishes iff `u = -(kernelGain H *ᵥ X)`. -/
theorem fderiv_half_dotProduct_kernel_eq_zero_iff [Fintype d] [DecidableEq m]
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.IsSymm) (hH₂₂ : IsUnit H.toBlocks₂₂)
    (X : d → ℝ) (u : m → ℝ) :
    fderiv ℝ (fun w : m → ℝ ↦ (1 / 2 : ℝ) * (Sum.elim X w ⬝ᵥ (H *ᵥ Sum.elim X w))) u = 0 ↔
      u = -(kernelGain H *ᵥ X) := by
  rw [(hasFDerivAt_half_dotProduct_kernel hH X u).fderiv]
  have hzero_iff : (∑ i : m, ((H.toBlocks₂₁ *ᵥ X + H.toBlocks₂₂ *ᵥ u) i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i) = 0 ↔
      H.toBlocks₂₁ *ᵥ X + H.toBlocks₂₂ *ᵥ u = 0 := by
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
    · simpa [sum_apply, Pi.single_apply] using DFunLike.congr_fun h (Pi.single j 1)
    · simp_rw [h, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  rw [hzero_iff]
  have hdet : IsUnit H.toBlocks₂₂.det := (isUnit_iff_isUnit_det _).mp hH₂₂
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hinv := congrArg (H.toBlocks₂₂⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_right h)
    rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_neg, mulVec_mulVec,
      ← kernelGain_def] at hinv
  · rintro rfl
    rw [kernelGain_def, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul, add_neg_cancel]

/-- **Discounted Q-function Bellman identity**: if `discRiccatiStep T B₁ Q₁ R γ P = P` (`0 ≤ γ`,
`R.PosDef`, `P.PosSemidef`) and `H = lqtKernelMat T B₁ Q₁ R γ P`, then for any `(X, u)` and
`Z' = Sum.elim (T *ᵥ X + B₁ *ᵥ u) (-(kernelGain H *ᵥ (T *ᵥ X + B₁ *ᵥ u)))`,
`Z ⬝ᵥ (H *ᵥ Z) = X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) + γ * (Z' ⬝ᵥ (H *ᵥ Z'))`. -/
theorem qBellman_discounted_eq [Fintype d] [DecidableEq m]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ}
    {γ : ℝ} {P : Matrix d d ℝ}
    (hγ : 0 ≤ γ) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : discRiccatiStep T B₁ Q₁ R γ P = P) (X : d → ℝ) (u : m → ℝ) :
    let H := lqtKernelMat T B₁ Q₁ R γ P
    let Z := Sum.elim X u
    let X' := T *ᵥ X + B₁ *ᵥ u
    let Z' := Sum.elim X' (-(kernelGain H *ᵥ X'))
    Z ⬝ᵥ (H *ᵥ Z) = X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) + γ * (Z' ⬝ᵥ (H *ᵥ Z')) := by
  intro H Z X' Z'
  have hZ' : Z' ⬝ᵥ (H *ᵥ Z') = X' ⬝ᵥ (P *ᵥ X') := by
    dsimp only [Z', H]
    rw [dotProduct_lqtKernelMat_mulVec, kernelGain_lqtKernelMat,
      disc_step_completion_of_squares T B₁ Q₁ hγ hR hP X' _, neg_add_cancel, mulVec_zero,
      dotProduct_zero, add_zero, hdare]
  rw [dotProduct_lqtKernelMat_mulVec, hZ']

/-- **Counterexample to the undiscounted Q-Bellman display**: on the augmented LQT system
`n = m = Fin 1`, `A = B = F = Q = R = 1`, `γ = 2 / 3` (`P* = (3 / 2) • Q₁`), all standing
assumptions hold (`0 < γ < 1`, `Q.PosDef`, `R.PosDef`, stabilizable, detectable,
`IsDiscStabilizingARE`), yet the undiscounted equation omits `γ` and fails along the optimal greedy
policy `u = -(kernelGain H *ᵥ X)`. -/
theorem exists_qBellman_undiscounted_counterexample :
    let One1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let γ : ℝ := 2 / 3
    let T := lqtAugSysMat One1 One1
    let B₁ := lqtAugInputMat One1
    let Q₁ := lqtAugWeightMat One1
    0 < γ ∧ γ < 1 ∧ One1.PosDef ∧ IsStabilizable One1 One1 ∧ IsDetectable One1 One1 ∧
      ∃ P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
        IsDiscStabilizingARE T B₁ Q₁ One1 γ P ∧
        ∃ X : Fin 1 ⊕ Fin 1 → ℝ,
          let H := lqtKernelMat T B₁ Q₁ One1 γ P
          let u := -(kernelGain H *ᵥ X)
          let Z := Sum.elim X u
          let X' := T *ᵥ X + B₁ *ᵥ u
          let Z' := Sum.elim X' (-(kernelGain H *ᵥ X'))
          Z ⬝ᵥ (H *ᵥ Z) ≠ X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (One1 *ᵥ u) + Z' ⬝ᵥ (H *ᵥ Z') := by
  intro One1 γ T B₁ Q₁
  have hγ0 : 0 < γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  have hstab : IsStabilizable One1 One1 := isStabilizable_iff.mpr
    ⟨1, by simpa [One1] using (isSchurStable_zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsSchurStable)⟩
  have hdet : IsDetectable One1 One1 := isDetectable_iff.mpr
    ⟨1, by simpa [One1] using (isSchurStable_zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsSchurStable)⟩
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := (3 / 2 : ℝ) • Q₁
  have hP_psd : P.PosSemidef :=
    (posSemidef_lqtAugWeightMat PosDef.one.posSemidef).smul (by norm_num)
  have hHess : discControlHessian B₁ One1 γ P = (2 : ℝ) • One1 := by
    ext i j; fin_cases i; fin_cases j
    simp [B₁, One1, γ, P, Q₁, lqtAugInputMat_def, lqtAugWeightMat_eq_fromBlocks, Matrix.mul_apply]
    norm_num
  have hHess_inv : (discControlHessian B₁ One1 γ P)⁻¹ = (1 / 2 : ℝ) • One1 := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [hHess, Matrix.inv_smul One1 (2 : ℝ) (by simp [One1]), inv_one, invOf_eq_inv]; norm_num
  have hGain : discLqtGain T B₁ One1 γ P = (1 / 2 : ℝ) • lqtDiffMat (Fin 1) := by
    rw [discLqtGain_def, hHess_inv]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [T, B₁, One1, γ, P, Q₁, lqtAugSysMat_def, lqtAugInputMat_def,
        lqtAugWeightMat_eq_fromBlocks, lqtDiffMat_def, Matrix.mul_apply]
  have hdare : discRiccatiStep T B₁ Q₁ One1 γ P = P := by
    rw [discRiccatiStep_def, hHess_inv]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [T, B₁, One1, γ, P, Q₁, lqtAugSysMat_def, lqtAugInputMat_def,
        lqtAugWeightMat_eq_fromBlocks, Matrix.mul_apply] <;> norm_num
  have hK_stab : IsDiscStabilizing T B₁ γ (discLqtGain T B₁ One1 γ P) := by
    have hcl : T - B₁ * discLqtGain T B₁ One1 γ P =
        fromBlocks ((1 / 2 : ℝ) • One1) ((1 / 2 : ℝ) • One1) 0 One1 := by
      rw [hGain]; dsimp only [T, B₁]; rw [lqtAugSysMat_def, lqtAugInputMat_def, lqtDiffMat_def]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [One1]; norm_num
    rw [isDiscStabilizing_iff, hcl, fromBlocks_smul, smul_zero]
    exact isSchurStable_fromBlocks_zero₂₁ _
      (isSchurStable_smul_of_abs_le_one (isSchurStable_smul_one (by norm_num : |(1 / 2 : ℝ)| < 1))
        (by rw [abs_of_nonneg (Real.sqrt_nonneg γ)]; exact Real.sqrt_le_one.mpr hγ1.le))
      (isSchurStable_sqrt_one_of_lt_one hγ1)
  refine ⟨hγ0, hγ1, PosDef.one, hstab, hdet, P,
    isDiscStabilizingARE_iff.mpr ⟨hP_psd, hdare, hK_stab⟩, Sum.elim 1 0, ?_⟩
  intro H u Z X' Z' hbad
  have hgood := qBellman_discounted_eq hγ0.le (PosDef.one : One1.PosDef) hP_psd hdare (Sum.elim 1 0)
    u
  have hZ'0 : Z' ⬝ᵥ (H *ᵥ Z') = 0 := by
    dsimp only [H, Z, X', Z'] at hgood hbad
    exact (mul_eq_zero.mp (by linarith : (1 - γ) * (Z' ⬝ᵥ (H *ᵥ Z')) = 0)).resolve_left
      (by norm_num [γ])
  have hZ'_pos : Z' ⬝ᵥ (H *ᵥ Z') = 3 / 8 := by
    have hZ'_eq : Z' ⬝ᵥ (H *ᵥ Z') = X' ⬝ᵥ (P *ᵥ X') := by
      dsimp only [Z', H]
      rw [dotProduct_lqtKernelMat_mulVec, kernelGain_lqtKernelMat,
        disc_step_completion_of_squares T B₁ Q₁ hγ0.le PosDef.one hP_psd X' _, neg_add_cancel,
        mulVec_zero, dotProduct_zero, add_zero, hdare]
    have hu_eq : u = -(1 / 2 : ℝ) • (1 : Fin 1 → ℝ) := by
      dsimp only [u, H]
      rw [kernelGain_lqtKernelMat, hGain, smul_mulVec, lqtDiffMat_mulVec_sumElim, sub_zero,
        neg_smul]
    have hX'_eq : X' = Sum.elim ((1 / 2 : ℝ) • (1 : Fin 1 → ℝ)) 0 := by
      dsimp only [X', T, B₁]; rw [hu_eq, lqtAugSysMat_mulVec_sumElim, lqtAugInputMat_mulVec]
      ext (i | i) <;> fin_cases i <;> simp [One1]; norm_num
    rw [hZ'_eq, hX'_eq]; dsimp only [P, Q₁]
    rw [smul_mulVec, dotProduct_smul, dotProduct_lqtAugWeightMat_mulVec, sub_zero]
    norm_num [One1, dotProduct]
  linarith
end GreedyMinimizationAndBellman

/-! ### Section 2: Kronecker Vectorization Trick and Symmetric Matrix Dimension -/

section KroneckerAndSymmDim

/-- Kronecker quadratic regressor vector `kroneckerQuadVec z = fun (i, j) ↦ z i * z j`
representing $Z^\top \otimes Z^\top$. -/
def kroneckerQuadVec {ι : Type*} (z : ι → ℝ) : ι × ι → ℝ := fun ij ↦ z ij.1 * z ij.2

/-- Definitional formula for `Papers.arxiv_2307_07039.kroneckerQuadVec`. -/
theorem kroneckerQuadVec_def {ι : Type*} (z : ι → ℝ) :
    kroneckerQuadVec z = fun ij ↦ z ij.1 * z ij.2 := rfl

@[simp, grind =] lemma kroneckerQuadVec_apply {ι : Type*} (z : ι → ℝ) (ij : ι × ι) :
    kroneckerQuadVec z ij = z ij.1 * z ij.2 := rfl
/-- Swapping coordinates fixes `Papers.arxiv_2307_07039.kroneckerQuadVec z`. -/
@[grind =] theorem kroneckerQuadVec_swap {ι : Type*} (z : ι → ℝ) (ij : ι × ι) :
    kroneckerQuadVec z ij.swap = kroneckerQuadVec z ij := mul_comm (z ij.2) (z ij.1)
@[simp] lemma kroneckerQuadVec_comp_swap {ι : Type*} (z : ι → ℝ) :
    kroneckerQuadVec z ∘ Prod.swap = kroneckerQuadVec z := funext (kroneckerQuadVec_swap z)
/-- Vectorizing `Matrix.of fun i j ↦ z i * z j` yields
`Papers.arxiv_2307_07039.kroneckerQuadVec z`. -/
theorem vec_of_mul_eq_kroneckerQuadVec {ι : Type*} (z : ι → ℝ) :
    (Matrix.of fun i j ↦ z i * z j).vec = kroneckerQuadVec z :=
  funext fun ⟨i, j⟩ ↦ mul_comm (z j) (z i)
@[simp] lemma replicateRow_kronecker_apply {ι : Type*} (z : ι → ℝ) (ij : ι × ι) :
    (replicateRow Unit z ⊗ₖ replicateRow Unit z) ((), ()) ij = kroneckerQuadVec z ij := rfl

/-- **Matrix Kronecker vectorization identity** (`(Zᵀ ⊗ Zᵀ) vec(H) = vec(Zᵀ H Z)`). -/
theorem replicateRow_kronecker_mulVec_vec {ι : Type*} [Fintype ι] (z : ι → ℝ) (H : Matrix ι ι ℝ) :
    (replicateRow Unit z ⊗ₖ replicateRow Unit z) *ᵥ H.vec =
      (replicateRow Unit z * H * replicateCol Unit z).vec := by
  rw [kronecker_mulVec_vec, transpose_replicateRow]

/-- **Kronecker quadratic-form vectorization identity ("vector trick")**:
`kroneckerQuadVec z ⬝ᵥ H.vec = z ⬝ᵥ (H *ᵥ z)` for any square matrix `H : Matrix ι ι ℝ`. -/
@[simp, grind =]
theorem kroneckerQuadVec_dotProduct_vec {ι : Type*} [Fintype ι] (z : ι → ℝ) (H : Matrix ι ι ℝ) :
    kroneckerQuadVec z ⬝ᵥ H.vec = z ⬝ᵥ (H *ᵥ z) := by
  simp only [dotProduct, kroneckerQuadVec_apply, vec, mulVec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Vectorized discounted Q-Bellman identity**: `(Zᵀ ⊗ Zᵀ) vec(H) = Xᵀ Q₁ X + uᵀ R u +
γ (Z'ᵀ ⊗ Z'ᵀ) vec(H)` for `H = lqtKernelMat T B₁ Q₁ R γ P` along a discounted ARE solution `P`. -/
theorem qBellman_kronecker_vec_eq {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ}
    {γ : ℝ} {P : Matrix d d ℝ}
    (hγ : 0 ≤ γ) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : discRiccatiStep T B₁ Q₁ R γ P = P) (X : d → ℝ) (u : m → ℝ) :
    let H := lqtKernelMat T B₁ Q₁ R γ P
    let Z := Sum.elim X u
    let X' := T *ᵥ X + B₁ *ᵥ u
    let Z' := Sum.elim X' (-(kernelGain H *ᵥ X'))
    kroneckerQuadVec Z ⬝ᵥ H.vec =
      X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) + γ * (kroneckerQuadVec Z' ⬝ᵥ H.vec) := by
  intro H Z X' Z'
  rw [kroneckerQuadVec_dotProduct_vec, kroneckerQuadVec_dotProduct_vec]
  exact qBellman_discounted_eq hγ hR hP hdare X u

/-- Order-free `R`-linear isomorphism between `Matrix.symmMatrixSubmodule ι R` and `Sym2 ι → R`. -/
def symmMatrixSym2LinearEquiv (ι R : Type*) [CommSemiring R] :
    symmMatrixSubmodule ι R ≃ₗ[R] (Sym2 ι → R) where
  toFun S := Sym2.lift ⟨fun i j ↦ S.1 i j, fun i j ↦ S.2.apply j i⟩
  invFun g := ⟨Matrix.of fun i j ↦ g s(i, j), Matrix.ext fun i j ↦ by simp [Sym2.eq_swap]⟩
  map_add' _ _ := funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z
  map_smul' _ _ := funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z
  left_inv _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  right_inv _ := funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z

/-- Definitional formula for `Papers.arxiv_2307_07039.symmMatrixSym2LinearEquiv`. -/
theorem symmMatrixSym2LinearEquiv_def (ι R : Type*) [CommSemiring R] :
    symmMatrixSym2LinearEquiv ι R =
      { toFun := fun S ↦ Sym2.lift ⟨fun i j ↦ S.1 i j, fun i j ↦ S.2.apply j i⟩
        invFun := fun g ↦
          ⟨Matrix.of fun i j ↦ g s(i, j), Matrix.ext fun i j ↦ by simp [Sym2.eq_swap]⟩
        map_add' := fun _ _ ↦ funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z
        map_smul' := fun _ _ ↦ funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z
        left_inv := fun _ ↦ Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
        right_inv := fun _ ↦ funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z } := rfl

@[simp, grind =] lemma symmMatrixSym2LinearEquiv_apply_mk {ι R : Type*} [CommSemiring R]
    (S : symmMatrixSubmodule ι R) (i j : ι) :
    symmMatrixSym2LinearEquiv ι R S s(i, j) = S.1 i j := rfl
@[simp, grind =] lemma coe_symmMatrixSym2LinearEquiv_symm_apply {ι R : Type*} [CommSemiring R]
    (g : Sym2 ι → R) (i j : ι) :
    ((symmMatrixSym2LinearEquiv ι R).symm g).1 i j = g s(i, j) := rfl

/-- Over any field `K` and finite index type `ι`, `Matrix.symmMatrixSubmodule ι K` has dimension
`|ι| * (|ι| + 1) / 2`. -/
theorem finrank_symmMatrixSubmodule_of_fintype (ι K : Type*) [Fintype ι] [Field K] :
    Module.finrank K (symmMatrixSubmodule ι K) = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  classical
  rw [(symmMatrixSym2LinearEquiv ι K).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private lemma card_lqtStateActionIndex (n m : ℕ) :
    Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin m) = 2 * n + m := by simp; omega

/-- **Degrees of freedom of symmetric LQT kernel matrices**: `(2 * n + m) * (2 * n + m + 1) / 2`. -/
theorem finrank_symmMatrixSubmodule_lqtStateAction (n m : ℕ) :
    Module.finrank ℝ (symmMatrixSubmodule ((Fin n ⊕ Fin n) ⊕ Fin m) ℝ) =
      (2 * n + m) * (2 * n + m + 1) / 2 := by
  rw [finrank_symmMatrixSubmodule_of_fintype, card_lqtStateActionIndex]

/-- **Kernel matrix shape and degree-of-freedom reconciliation**: `(Fin n ⊕ Fin n) ⊕ Fin m` has
cardinality `2 * n + m` (`2 * n + m ≠ 2 * n + m + 1`), while its symmetric matrix subspace has
exact dimension `(2 * n + m) * (2 * n + m + 1) / 2`. -/
theorem lqtStateAction_dim_and_not_rect (n m : ℕ) :
    Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin m) = 2 * n + m ∧ 2 * n + m ≠ 2 * n + m + 1 ∧
      Module.finrank ℝ (symmMatrixSubmodule ((Fin n ⊕ Fin n) ⊕ Fin m) ℝ) =
        (2 * n + m) * (2 * n + m + 1) / 2 :=
  ⟨card_lqtStateActionIndex n m, by omega, finrank_symmMatrixSubmodule_lqtStateAction n m⟩

/-- Concrete BAAM state-action dimension (`n = 6, m = 7`): `19` (matching `H^0 = I_19`). -/
theorem card_baamStateActionIndex : Fintype.card ((Fin 6 ⊕ Fin 6) ⊕ Fin 7) = 19 :=
  card_lqtStateActionIndex 6 7

/-- Concrete BAAM symmetric kernel dimension (`n = 6, m = 7`): `190` degrees of freedom. -/
theorem finrank_symmMatrixSubmodule_baam :
    Module.finrank ℝ (symmMatrixSubmodule ((Fin 6 ⊕ Fin 6) ⊕ Fin 7) ℝ) = 190 := by
  rw [finrank_symmMatrixSubmodule_lqtStateAction]
end KroneckerAndSymmDim

end Papers.arxiv_2307_07039
