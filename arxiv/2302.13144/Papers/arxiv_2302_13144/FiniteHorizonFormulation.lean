module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Papers.arxiv_2302_13144.Formulation

import PaperLib.Optimization.Control.Riccati.FiniteHorizon
import PaperLib.Optimization.Control.Riccati.Perturbation

/-!
# Section 2.2 Preliminaries: Finite-Horizon Discrete-Time LQR and Optimality

Formalization of Section 2.2 (Finite-Horizon LQR) of Xiangyuan Zhang and Tamer Başar, *"Revisiting
LQR Control from the Perspective of Receding-Horizon Policy Gradient"* (`arXiv:2302.13144`):
1. **Backward Riccati difference equation (RDE) and optimal feedback gains**: `rdeMatrix`,
   `rdeMatrix_self`, `rdeMatrix_step`, `posSemidef_rdeMatrix`, `posDef_rdeMatrix`, and
   `finiteOptGain`.
2. **Closed-loop state covariance recursion and finite-horizon LQR costs**:
   `closedLoopGramianTV`, `vecSecondMoment_closedLoopStateTV`, `finiteLqrCost`,
   `finiteLqrStochasticCost`, and `finiteLqrStochasticCost_eq_finiteLqrCost`.
3. **Completion of squares, global optimality, and sharp uniqueness characterizations**:
   `finiteLqrCost_eq_completion_of_squares`, `finiteLqrCost_opt_eq`, `finiteLqrCost_opt_le`,
   `finiteLqrCost_eq_opt_iff`, `finiteLqrCost_eq_opt_iff_of_isUnit`, and
   `finiteLqrStochasticCost_eq_opt_iff`.
4. **Erratum counterexample and intended-domain non-vacuity witness**:
   `exists_nonunique_finiteOptGain_singular_fin_one` and `exists_formulation_lqr_witness`.

## Main declarations

- `Papers.arxiv_2302_13144.rdeMatrix`, `Papers.arxiv_2302_13144.finiteOptGain`,
  `Papers.arxiv_2302_13144.closedLoopGramianTV`, `Papers.arxiv_2302_13144.finiteLqrCost`,
  `Papers.arxiv_2302_13144.finiteLqrStochasticCost`,
  `Papers.arxiv_2302_13144.finiteLqrStochasticCost_eq_finiteLqrCost`,
  `Papers.arxiv_2302_13144.finiteLqrCost_eq_completion_of_squares`,
  `Papers.arxiv_2302_13144.finiteLqrCost_opt_eq`,
  `Papers.arxiv_2302_13144.finiteLqrCost_opt_le`,
  `Papers.arxiv_2302_13144.finiteLqrCost_eq_opt_iff`,
  `Papers.arxiv_2302_13144.finiteLqrCost_eq_opt_iff_of_isUnit`,
  `Papers.arxiv_2302_13144.finiteLqrStochasticCost_eq_opt_iff`,
  `Papers.arxiv_2302_13144.exists_nonunique_finiteOptGain_singular_fin_one`,
  `Papers.arxiv_2302_13144.exists_formulation_lqr_witness`.

## Source correspondence

In `formulation.tex` (`arXiv:2302.13144`, Section 2.2):
- `\label{eqn:finite_LQR}` (Eq. `(2.7)`), `\label{eqn:finite_lqr_gain}` (Eq. `(2.8)`),
  `\label{eqn:RDE}` (Eq. `(2.9)`): `rdeMatrix`, `rdeMatrix_self`, `rdeMatrix_step`,
  `finiteOptGain`, `closedLoopGramianTV`, `finiteLqrCost`, `finiteLqrStochasticCost`,
  `finiteLqrStochasticCost_eq_finiteLqrCost`, `finiteLqrCost_eq_completion_of_squares`,
  `finiteLqrCost_opt_eq`, `finiteLqrCost_opt_le`, `finiteLqrCost_eq_opt_iff`,
  `finiteLqrCost_eq_opt_iff_of_isUnit`, `finiteLqrStochasticCost_eq_opt_iff`.

## Formalization Notes

- **`formulation.tex`, lines 36–39, Equation `(2.8)` in `arXiv:2302.13144`**: Section 2.2
  parametrizes
  `\eqref{eqn:finite_LQR}` over gain sequences `{K_t}_{t=0}^{N-1}` with `Q > 0`, `R > 0`,
  `Q_N ≥ 0`, and `Σ_0 > 0`, and states that *"The unique optimal control policy in the
  finite-horizon LQR is time-varying and can be computed by
  `K^*_t = (R + B^\top P^*_{t+1} B)^{-1} B^\top P^*_{t+1} A`."* While the induced optimal control
  trajectory `u^*_t = -K^*_t x_t` and covariance action `K_t S_t` are unique for all `(A, B)`,
  `{K_t}` itself need not be unique when `A` is singular
  (`exists_nonunique_finiteOptGain_singular_fin_one`); sharp repaired characterizations are proved
  in `finiteLqrCost_eq_opt_iff`, `finiteLqrStochasticCost_eq_opt_iff`, and
  `finiteLqrCost_eq_opt_iff_of_isUnit`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2302_13144

section PrivateHelpers

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma dotProduct_neg_mulVec_self {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (x : n → ℝ) :
    (-(K *ᵥ x)) ⬝ᵥ (R *ᵥ (-(K *ᵥ x))) = x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) := by
  rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Kᵀ,
    Matrix.vecMul_transpose]

private lemma trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    0 ≤ (M₁ * M₂).trace := by
  classical
  set C := CFC.sqrt M₂
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₂)).isHermitian.isSymm.eq
  have hC : C * Cᵀ = M₂ := by rw [hCsymm]; exact CFC.sqrt_mul_sqrt_self M₂ h₂.nonneg
  have htr : (M₁ * M₂).trace = (Cᵀ * M₁ * C).trace := by
    rw [← hC, ← Matrix.mul_assoc M₁ C Cᵀ, Matrix.trace_mul_cycle]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun i _ ↦ (posSemidef_transpose_mul_mul C h₁).diag_nonneg

private lemma eq_zero_of_posSemidef_of_trace_eq_zero {n : Type*} [Fintype n]
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (htr : N.trace = 0) : N = 0 := by
  classical
  have hdiag : ∀ i : n, N i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hN.diag_nonneg).mp
      (show (∑ k : n, N k k) = 0 from htr) i (Finset.mem_univ i)
  have hsymm : N.IsSymm := hN.isHermitian.isSymm
  ext i j
  let u : n → ℝ := Pi.single i 1
  let w : n → ℝ := Pi.single j 1
  have hquad : 0 ≤ (u + (-N i j) • w) ⬝ᵥ (N *ᵥ (u + (-N i j) • w)) := by
    simpa only [star_trivial] using hN.dotProduct_mulVec_nonneg (u + (-N i j) • w)
  have hquad_val : (u + (-N i j) • w) ⬝ᵥ (N *ᵥ (u + (-N i j) • w)) =
      N i i + (-N i j) * N j i + (-N i j) * (N i j + (-N i j) * N j j) := by
    simp only [u, w, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, Matrix.mulVec_single_one, single_dotProduct,
      Matrix.col_apply, smul_eq_mul, one_mul]
  rw [hquad_val, hdiag i, hdiag j, (hsymm.apply j i).symm] at hquad
  exact mul_self_eq_zero.mp (le_antisymm (by nlinarith) (mul_self_nonneg _))

private lemma eq_zero_of_transpose_mul_mul_eq_zero {n m : Type*} [Fintype m]
    {Δ : Matrix m n ℝ} {S : Matrix m m ℝ} (hS : S.PosDef) (h : Δᵀ * S * Δ = 0) : Δ = 0 := by
  ext i j
  let col : m → ℝ := fun r ↦ Δ r j
  have hcol_quad : col ⬝ᵥ (S *ᵥ col) = 0 := by
    have hjj := congrFun (congrFun h j) j
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply] at hjj
    simp_rw [Finset.sum_mul, mul_assoc] at hjj; rw [Finset.sum_comm] at hjj
    simpa only [col, dotProduct, Matrix.mulVec, Finset.mul_sum] using hjj
  have hScol : S *ᵥ col = S *ᵥ (0 : m → ℝ) := by
    rw [Matrix.mulVec_zero]
    exact hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hcol_quad)
  exact congrFun (hS.mulVec_injective hScol) i

private lemma mul_eq_zero_of_transpose_mul_mul_mul_trace_eq_zero
    {n m : Type*} [Fintype n] [Fintype m]
    {Δ : Matrix m n ℝ} {S : Matrix m m ℝ} {Gram : Matrix n n ℝ}
    (hS : S.PosDef) (hGram : Gram.PosSemidef)
    (htr : ((Δᵀ * S * Δ) * Gram).trace = 0) : Δ * Gram = 0 := by
  classical
  set C := CFC.sqrt Gram
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Gram)).isHermitian.isSymm.eq
  have hC : C * Cᵀ = Gram := by rw [hCsymm]; exact CFC.sqrt_mul_sqrt_self Gram hGram.nonneg
  set N : Matrix n n ℝ := Cᵀ * (Δᵀ * S * Δ) * C
  have hN_tr : N.trace = 0 := by
    dsimp only [N]; rw [← hC, ← Matrix.mul_assoc (Δᵀ * S * Δ) C Cᵀ, Matrix.trace_mul_cycle] at htr
    exact htr
  have hN_fac : (Δ * C)ᵀ * S * (Δ * C) = 0 := by
    rw [show (Δ * C)ᵀ * S * (Δ * C) = N by
      dsimp only [N]; rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]]
    exact eq_zero_of_posSemidef_of_trace_eq_zero
      (posSemidef_transpose_mul_mul C (posSemidef_transpose_mul_mul Δ hS.posSemidef)) hN_tr
  calc Δ * Gram = (Δ * C) * Cᵀ := by rw [← hC, Matrix.mul_assoc]
    _ = 0 := by rw [eq_zero_of_transpose_mul_mul_eq_zero hS hN_fac, Matrix.zero_mul]

private lemma ae_forall_lt_of_forall_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ → Ω → Prop} {N : ℕ} (h : ∀ t < N, ∀ᵐ ω ∂μ, P t ω) :
    ∀ᵐ ω ∂μ, ∀ t < N, P t ω :=
  ((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
    fun t ht ↦ h t (Finset.mem_range.mp ht)).mono fun _ hω t ht ↦ hω t (Finset.mem_range.mpr ht)

private lemma posDef_fin_two_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have hexp : star x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 +
        ((M 0 0 * M 1 1 - M 0 1 * M 0 1) / M 0 0) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, (hSymm.apply 1 0).symm]
    field_simp [h00.ne']; ring
  rw [hexp]
  have hterm1 : 0 ≤ M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 := by positivity
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    have h1 : 0 < M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 := by
      rw [hx1, mul_zero, add_zero]; exact mul_pos h00 (sq_pos_of_ne_zero hx0)
    rw [hx1] at h1 ⊢; norm_num; linarith
  · have h2 : 0 < ((M 0 0 * M 1 1 - M 0 1 * M 0 1) / M 0 0) * (x 1) ^ 2 :=
      mul_pos (div_pos hdet h00) (sq_pos_of_ne_zero hx1)
    linarith

private lemma posDef_fin_two_symm {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b * b) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  posDef_fin_two_of_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simpa using ha) (by simpa using hdet)

end PrivateHelpers

/-! ### Finite-Horizon LQR Definitions, Recursions, and Costs -/

section FiniteHorizonLQR

section FiniteHorizonDefinitions

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Backward Riccati difference equation (RDE) matrix $P_t^*$ at step $t$ on horizon $N$ with
terminal weight $P_N^* = Q_N$, given by `Matrix.riccatiIter A B Q R QN (N - t)`. -/
noncomputable def rdeMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) : Matrix n n ℝ :=
  Matrix.riccatiIter A B Q R QN (N - t)

/-- Definitional formula for `rdeMatrix`. -/
theorem rdeMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) :
    rdeMatrix A B Q R QN N t = Matrix.riccatiIter A B Q R QN (N - t) := rfl

/-- Pointwise evaluation of `rdeMatrix`. -/
@[simp, grind =] lemma rdeMatrix_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) :
    rdeMatrix A B Q R QN N t = Matrix.riccatiIter A B Q R QN (N - t) := rfl

/-- Terminal boundary condition `rdeMatrix A B Q R QN N N = QN` at $t = N$. -/
theorem rdeMatrix_self (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) :
    rdeMatrix A B Q R QN N N = QN := by simp [rdeMatrix_apply]

/-- Terminal boundary condition `rdeMatrix A B Q R QN N t = QN` for all $t \ge N$. -/
theorem rdeMatrix_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) {N t : ℕ} (ht : N ≤ t) :
    rdeMatrix A B Q R QN N t = QN := by
  rw [rdeMatrix_apply, Nat.sub_eq_zero_of_le ht, Matrix.riccatiIter_zero]

/-- One-step backward Riccati difference equation
$P_t^* = \mathcal{T}_{A, B, Q, R}(P_{t+1}^*)$ for all $t < N$. -/
theorem rdeMatrix_step (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) {N t : ℕ} (ht : t < N) :
    rdeMatrix A B Q R QN N t = Matrix.riccatiStep A B Q R (rdeMatrix A B Q R QN N (t + 1)) := by
  rw [rdeMatrix_apply, rdeMatrix_apply, show N - t = (N - (t + 1)) + 1 by omega,
    Matrix.riccatiIter_succ]

/-- Symmetry of `rdeMatrix A B Q R QN N t` when `Q`, `R`, and `QN` are symmetric. -/
theorem isSymm_rdeMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    (N t : ℕ) : (rdeMatrix A B Q R QN N t).IsSymm := by
  rw [rdeMatrix_apply]
  induction N - t with
  | zero => exact hQN
  | succ k ih => rw [Matrix.riccatiIter_succ]; exact Matrix.isSymm_riccatiStep A B hQ hR ih

/-- Positive semidefiniteness of `rdeMatrix A B Q R QN N t` when `Q.PosSemidef`, `R.PosDef`,
and `QN.PosSemidef`. -/
theorem posSemidef_rdeMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (N t : ℕ) : (rdeMatrix A B Q R QN N t).PosSemidef := by
  rw [rdeMatrix_apply]; exact Matrix.posSemidef_riccatiIter A B hQ hR hQN (N - t)

/-- Strict positive definiteness of `rdeMatrix A B Q R QN N t` for all $t < N$ when `Q.PosDef`,
`R.PosDef`, and `QN.PosSemidef`. -/
theorem posDef_rdeMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) {N t : ℕ} (ht : t < N) : (rdeMatrix A B Q R QN N t).PosDef := by
  rw [rdeMatrix_step A B Q R QN ht, Matrix.riccatiStep_eq_joseph A B hQ.posSemidef hR
    (posSemidef_rdeMatrix A B hQ.posSemidef hR hQN N (t + 1)), add_assoc]
  exact hQ.add_posSemidef ((posSemidef_transpose_mul_mul _ hR.posSemidef).add
    (posSemidef_transpose_mul_mul _ (posSemidef_rdeMatrix A B hQ.posSemidef hR hQN N (t + 1))))

/-- Strict positive definiteness of `rdeMatrix A B Q R QN N t` for all $t \in \mathbb{N}$ when
`Q.PosDef`, `R.PosDef`, and `QN.PosDef`. -/
theorem posDef_rdeMatrix_of_posDef (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hQN : QN.PosDef)
    (N t : ℕ) : (rdeMatrix A B Q R QN N t).PosDef := by
  by_cases ht : t < N
  · exact posDef_rdeMatrix A B hQ hR hQN.posSemidef ht
  · rwa [rdeMatrix_of_le A B Q R QN (Nat.not_lt.mp ht)]

/-- Optimal time-varying finite-horizon LQR feedback gain at step $t$ on horizon $N$:
$K_t^* = (R + B^\top P_{t+1}^* B)^{-1} B^\top P_{t+1}^* A$. -/
noncomputable def finiteOptGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) : Matrix m n ℝ :=
  Matrix.lqrGain A B R (rdeMatrix A B Q R QN N (t + 1))

/-- Definitional formula for `finiteOptGain`. -/
theorem finiteOptGain_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) :
    finiteOptGain A B Q R QN N t = Matrix.lqrGain A B R (rdeMatrix A B Q R QN N (t + 1)) := rfl

/-- Pointwise evaluation of `finiteOptGain`. -/
@[simp, grind =] lemma finiteOptGain_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N t : ℕ) :
    finiteOptGain A B Q R QN N t = Matrix.lqrGain A B R (rdeMatrix A B Q R QN N (t + 1)) := rfl

end FiniteHorizonDefinitions

section FiniteHorizonGramianAndCost

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Closed-loop state raw second-moment (Gramian) matrix recursion $S_t$ under a time-varying
feedback gain sequence $K_t$: $S_{t+1} = (A - B K_t) S_t (A - B K_t)^\top$. -/
def closedLoopGramianTV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (S₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => S₀
  | t + 1 => (A - B * K t) * closedLoopGramianTV A B K S₀ t * (A - B * K t)ᵀ

/-- Structural recursion characterization of `closedLoopGramianTV`. -/
theorem closedLoopGramianTV_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (S₀ : Matrix n n ℝ) :
    closedLoopGramianTV A B K S₀ =
      Nat.rec S₀ (fun t St ↦ (A - B * K t) * St * (A - B * K t)ᵀ) := by
  funext t; induction t with | zero => rfl | succ t ih => simp only [closedLoopGramianTV, ih]

/-- Initial condition `closedLoopGramianTV A B K S₀ 0 = S₀`. -/
@[simp, grind =] lemma closedLoopGramianTV_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (S₀ : Matrix n n ℝ) : closedLoopGramianTV A B K S₀ 0 = S₀ := rfl

/-- One-step recursion `closedLoopGramianTV A B K S₀ (t + 1) =
(A - B * K t) * S_t * (A - B * K t)ᵀ`. -/
@[simp, grind =] lemma closedLoopGramianTV_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (S₀ : Matrix n n ℝ) (t : ℕ) :
    closedLoopGramianTV A B K S₀ (t + 1) =
      (A - B * K t) * closedLoopGramianTV A B K S₀ t * (A - B * K t)ᵀ := rfl

/-- Symmetry of `closedLoopGramianTV A B K S₀ t` whenever `S₀` is symmetric. -/
theorem isSymm_closedLoopGramianTV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) {S₀ : Matrix n n ℝ} (hS₀ : S₀.IsSymm) (t : ℕ) :
    (closedLoopGramianTV A B K S₀ t).IsSymm := by
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    rw [closedLoopGramianTV_succ]
    simpa only [Matrix.transpose_transpose] using isSymm_transpose_mul_mul (A - B * K t)ᵀ ih

/-- Positive semidefiniteness of `closedLoopGramianTV A B K S₀ t` whenever `S₀.PosSemidef`. -/
theorem posSemidef_closedLoopGramianTV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (t : ℕ) :
    (closedLoopGramianTV A B K S₀ t).PosSemidef := by
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    rw [closedLoopGramianTV_succ]
    simpa only [Matrix.transpose_transpose] using posSemidef_transpose_mul_mul (A - B * K t)ᵀ ih

/-- Evolution of the coordinatewise raw second-moment matrix along `closedLoopStateTV`. -/
theorem vecSecondMoment_closedLoopStateTV {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x₀ : Ω → n → ℝ} (hX : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    ProbabilityTheory.vecSecondMoment μ (fun ω ↦ closedLoopStateTV A B K (x₀ ω) t) =
      closedLoopGramianTV A B K (ProbabilityTheory.vecSecondMoment μ x₀) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [closedLoopStateTV_succ, closedLoopGramianTV_succ]
    rw [ProbabilityTheory.vecSecondMoment_mulVec (A - B * K t)
        (closedLoopStateTV_memLp hX A B K t), ih]

/-- Finite-$N$-horizon LQR objective
$J(\{K_t\}) = \sum_{t=0}^{N-1} \mathrm{tr}\big((Q + K_t^\top R K_t) S_t\big) +
\mathrm{tr}(Q_N S_N)$ parametrized by initial state second moment `S₀`. -/
def finiteLqrCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) : ℝ :=
  (∑ t ∈ Finset.range N,
      ((Q + (K t)ᵀ * R * K t) * closedLoopGramianTV A B K S₀ t).trace) +
    (QN * closedLoopGramianTV A B K S₀ N).trace

/-- Definitional sum formula for `finiteLqrCost`. -/
theorem finiteLqrCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K =
      (∑ t ∈ Finset.range N,
          ((Q + (K t)ᵀ * R * K t) * closedLoopGramianTV A B K S₀ t).trace) +
        (QN * closedLoopGramianTV A B K S₀ N).trace := rfl

/-- At horizon $N = 0$, `finiteLqrCost` reduces to `(QN * S₀).trace`. -/
@[simp, grind =] lemma finiteLqrCost_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ 0 K = (QN * S₀).trace := by simp [finiteLqrCost]

/-- One-step horizon extension formula for `finiteLqrCost` at `N + 1`. -/
theorem finiteLqrCost_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ (N + 1) K =
      (∑ t ∈ Finset.range N,
          ((Q + (K t)ᵀ * R * K t) * closedLoopGramianTV A B K S₀ t).trace) +
        ((Q + (K N)ᵀ * R * K N) * closedLoopGramianTV A B K S₀ N).trace +
        (QN * closedLoopGramianTV A B K S₀ (N + 1)).trace := by
  rw [finiteLqrCost_def, Finset.sum_range_succ, add_assoc]

/-- Stochastic finite-$N$-horizon LQR objective
$J(\{K_t\}) = \mathbb{E}_{x_0 \sim \mu}\big[\sum_{t=0}^{N-1} x_t^\top (Q + K_t^\top R K_t) x_t +
x_N^\top Q_N x_N\big]$ along time-varying closed-loop trajectories `closedLoopStateTV`. -/
noncomputable def finiteLqrStochasticCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x₀ : Ω → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range N,
      closedLoopStateTV A B K (x₀ ω) t ⬝ᵥ
        ((Q + (K t)ᵀ * R * K t) *ᵥ closedLoopStateTV A B K (x₀ ω) t)) +
    closedLoopStateTV A B K (x₀ ω) N ⬝ᵥ
      (QN *ᵥ closedLoopStateTV A B K (x₀ ω) N) ∂μ

/-- Definitional expectation formula for `finiteLqrStochasticCost`. -/
theorem finiteLqrStochasticCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x₀ : Ω → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrStochasticCost μ x₀ A B Q R QN N K =
      ∫ ω, (∑ t ∈ Finset.range N,
          closedLoopStateTV A B K (x₀ ω) t ⬝ᵥ
            ((Q + (K t)ᵀ * R * K t) *ᵥ closedLoopStateTV A B K (x₀ ω) t)) +
        closedLoopStateTV A B K (x₀ ω) N ⬝ᵥ
          (QN *ᵥ closedLoopStateTV A B K (x₀ ω) N) ∂μ := rfl

/-- Pathwise agreement between the integrand of `finiteLqrStochasticCost` and
`Matrix.lqrFiniteCost` evaluated at `timeVaryingFeedbackControl A B K (x₀ ω)`. -/
theorem finiteLqrStochasticCost_eq_integral_lqrFiniteCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x₀ : Ω → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (K : ℕ → Matrix m n ℝ) :
    finiteLqrStochasticCost μ x₀ A B Q R QN N K =
      ∫ ω, Matrix.lqrFiniteCost A B Q R QN N (x₀ ω)
        (timeVaryingFeedbackControl A B K (x₀ ω)) ∂μ := by
  rw [finiteLqrStochasticCost_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp_rw [Matrix.lqrFiniteCost_def, controlTrajectory_timeVaryingFeedbackControl_eq,
    timeVaryingFeedbackControl_apply, dotProduct_neg_mulVec_self, ← dotProduct_add,
    ← Matrix.add_mulVec]

/-- Equality of stochastic finite-horizon LQR cost `finiteLqrStochasticCost` and deterministic
second-moment cost `finiteLqrCost` whenever `x₀` has coordinatewise finite second moment with
`ProbabilityTheory.vecSecondMoment μ x₀ = S₀`. -/
theorem finiteLqrStochasticCost_eq_finiteLqrCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x₀ : Ω → n → ℝ} (hX : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) {S₀ : Matrix n n ℝ}
    (hS₀ : ProbabilityTheory.vecSecondMoment μ x₀ = S₀) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrStochasticCost μ x₀ A B Q R QN N K = finiteLqrCost A B Q R QN S₀ N K := by
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range N,
      closedLoopStateTV A B K (x₀ ω) t ⬝ᵥ
        ((Q + (K t)ᵀ * R * K t) *ᵥ closedLoopStateTV A B K (x₀ ω) t)) μ :=
    integrable_finsetSum (Finset.range N) fun t _ ↦
      integrable_quad_closedLoopStateTV hX A B K t (Q + (K t)ᵀ * R * K t)
  rw [finiteLqrStochasticCost_def,
    integral_add hsum_int (integrable_quad_closedLoopStateTV hX A B K N QN),
    integral_finsetSum (Finset.range N) fun t _ ↦
      integrable_quad_closedLoopStateTV hX A B K t (Q + (K t)ᵀ * R * K t), finiteLqrCost_def]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment
        (Q + (K t)ᵀ * R * K t) (closedLoopStateTV_memLp hX A B K t),
      vecSecondMoment_closedLoopStateTV hX A B K t, hS₀]
  · rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment
        QN (closedLoopStateTV_memLp hX A B K N),
      vecSecondMoment_closedLoopStateTV hX A B K N, hS₀]

private lemma closedLoopGramianTV_step_congr (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K₁ K₂ : Matrix m n ℝ) {G₁ G₂ : Matrix n n ℝ} (hG : G₁ = G₂) (hGsymm : G₂.IsSymm)
    (hKG : K₁ * G₂ = K₂ * G₂) :
    (A - B * K₁) * G₁ * (A - B * K₁)ᵀ = (A - B * K₂) * G₂ * (A - B * K₂)ᵀ := by
  subst hG
  have hGK : G₁ * K₁ᵀ = G₁ * K₂ᵀ := by
    have htr := congrArg Matrix.transpose hKG
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hGsymm.eq] at htr
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc K₁ G₁ Aᵀ, hKG, Matrix.mul_assoc K₂ G₁ Aᵀ,
    ← Matrix.mul_assoc K₁ G₁ (K₁ᵀ * Bᵀ), hKG, Matrix.mul_assoc K₂ G₁ (K₁ᵀ * Bᵀ),
    ← Matrix.mul_assoc G₁ K₁ᵀ Bᵀ, hGK, Matrix.mul_assoc G₁ K₂ᵀ Bᵀ]

end FiniteHorizonGramianAndCost

section FiniteHorizonOptimality

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Finite-horizon LQR matrix completion-of-squares identity**: for any horizon $N$ and policy
sequence $K : \mathbb{N} \to M_{m \times n}(\mathbb{R})$, `finiteLqrCost A B Q R QN S₀ N K` equals
`(rdeMatrix A B Q R QN N 0 * S₀).trace` plus the sum of control-deviation quadratic trace terms
over $0 \le t < N$. -/
theorem finiteLqrCost_eq_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (S₀ : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K =
      (rdeMatrix A B Q R QN N 0 * S₀).trace +
        ∑ t ∈ Finset.range N,
          (((K t - finiteOptGain A B Q R QN N t)ᵀ *
              Matrix.lqrControlHessian B R (rdeMatrix A B Q R QN N (t + 1)) *
              (K t - finiteOptGain A B Q R QN N t)) *
            closedLoopGramianTV A B K S₀ t).trace := by
  let P : ℕ → Matrix n n ℝ := rdeMatrix A B Q R QN N
  let Kstar : ℕ → Matrix m n ℝ := finiteOptGain A B Q R QN N
  let S : ℕ → Matrix m m ℝ := fun t ↦ Matrix.lqrControlHessian B R (P (t + 1))
  let Gram : ℕ → Matrix n n ℝ := closedLoopGramianTV A B K S₀
  have hstep : ∀ t < N,
      ((Q + (K t)ᵀ * R * K t) * Gram t).trace =
        ((P t * Gram t).trace - (P (t + 1) * Gram (t + 1)).trace) +
          (((K t - Kstar t)ᵀ * S t * (K t - Kstar t)) * Gram t).trace := fun t ht ↦ by
    have hj := Matrix.lqr_matrix_joseph_completion_of_squares A B hQ hR
      (posSemidef_rdeMatrix A B hQ hR hQN N (t + 1)) (K t)
    have hnext : (P (t + 1) * Gram (t + 1)).trace =
        ((A - B * K t)ᵀ * P (t + 1) * (A - B * K t) * Gram t).trace := by
      dsimp only [Gram]
      rw [closedLoopGramianTV_succ, ← Matrix.mul_assoc (P (t + 1)) ((A - B * K t) * _) _,
        Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    have hjtr : ((Q + (K t)ᵀ * R * K t) * Gram t).trace +
        ((A - B * K t)ᵀ * P (t + 1) * (A - B * K t) * Gram t).trace =
        (P t * Gram t).trace + (((K t - Kstar t)ᵀ * S t * (K t - Kstar t)) * Gram t).trace := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.trace_add, ← Matrix.add_mul]
      congr 2; simpa only [Kstar, S, P, finiteOptGain_apply, rdeMatrix_step A B Q R QN ht] using hj
    linarith
  have htele : ∀ M ≤ N,
      (∑ t ∈ Finset.range M, ((P t * Gram t).trace - (P (t + 1) * Gram (t + 1)).trace)) =
        (P 0 * Gram 0).trace - (P M * Gram M).trace := fun M hMN ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hMN)]; ring
  rw [finiteLqrCost_def]
  change (∑ t ∈ Finset.range N, ((Q + (K t)ᵀ * R * K t) * Gram t).trace) + (QN * Gram N).trace = _
  rw [Finset.sum_congr rfl fun t ht ↦ hstep t (Finset.mem_range.mp ht), Finset.sum_add_distrib,
    htele N le_rfl, show P N = QN from rdeMatrix_self A B Q R QN N,
    show Gram 0 = S₀ from closedLoopGramianTV_zero A B K S₀]
  ring

/-- Value of `finiteLqrCost` at `finiteOptGain A B Q R QN N`: equals
`(rdeMatrix A B Q R QN N 0 * S₀).trace`. -/
theorem finiteLqrCost_opt_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (S₀ : Matrix n n ℝ) (N : ℕ) :
    finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) =
      (rdeMatrix A B Q R QN N 0 * S₀).trace := by
  rw [finiteLqrCost_eq_completion_of_squares A B hQ hR hQN S₀ N (finiteOptGain A B Q R QN N),
    Finset.sum_eq_zero fun t _ ↦ by simp, add_zero]

/-- Global optimality of `finiteOptGain A B Q R QN N` over all time-varying linear feedback policy
sequences `K : ℕ → Matrix m n ℝ` whenever `S₀.PosSemidef`. -/
theorem finiteLqrCost_opt_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) ≤
      finiteLqrCost A B Q R QN S₀ N K := by
  rw [finiteLqrCost_opt_eq A B hQ hR hQN S₀ N,
    finiteLqrCost_eq_completion_of_squares A B hQ hR hQN S₀ N K]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦ trace_mul_nonneg_of_posSemidef
    (posSemidef_transpose_mul_mul _ (Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rdeMatrix A B hQ hR hQN N (t + 1))).posSemidef)
    (posSemidef_closedLoopGramianTV A B K hS₀ t))

/-- **Uniqueness of the optimal finite-horizon feedback action on closed-loop state covariances**:
for any `S₀.PosSemidef`, `finiteLqrCost A B Q R QN S₀ N K` equals the optimal cost if and only if
`K t * S_t = finiteOptGain A B Q R QN N t * S_t` for all $0 \le t < N$. -/
theorem finiteLqrCost_eq_opt_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K =
        finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) ↔
      ∀ t < N, K t * closedLoopGramianTV A B K S₀ t =
        finiteOptGain A B Q R QN N t * closedLoopGramianTV A B K S₀ t := by
  rw [finiteLqrCost_opt_eq A B hQ hR hQN S₀ N,
    finiteLqrCost_eq_completion_of_squares A B hQ hR hQN S₀ N K, add_eq_left]
  let Δ : ℕ → Matrix m n ℝ := fun t ↦ K t - finiteOptGain A B Q R QN N t
  let S : ℕ → Matrix m m ℝ := fun t ↦
    Matrix.lqrControlHessian B R (rdeMatrix A B Q R QN N (t + 1))
  let Gram : ℕ → Matrix n n ℝ := closedLoopGramianTV A B K S₀
  have hnn : ∀ t ∈ Finset.range N, 0 ≤ (((Δ t)ᵀ * S t * Δ t) * Gram t).trace := fun t _ ↦
    trace_mul_nonneg_of_posSemidef (posSemidef_transpose_mul_mul (Δ t)
      (Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rdeMatrix A B hQ hR hQN N (t + 1))).posSemidef)
      (posSemidef_closedLoopGramianTV A B K hS₀ t)
  change (∑ t ∈ Finset.range N, (((Δ t)ᵀ * S t * Δ t) * Gram t).trace) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hmul := mul_eq_zero_of_transpose_mul_mul_mul_trace_eq_zero
      (Matrix.posDef_lqrControlHessian B hR (posSemidef_rdeMatrix A B hQ hR hQN N (t + 1)))
      (posSemidef_closedLoopGramianTV A B K hS₀ t) (h t (Finset.mem_range.mpr ht))
    rwa [Matrix.sub_mul, sub_eq_zero] at hmul
  · have hmul : Δ t * Gram t = 0 := by
      rw [Matrix.sub_mul, sub_eq_zero]; exact h t (Finset.mem_range.mp ht)
    rw [Matrix.mul_assoc ((Δ t)ᵀ * S t) (Δ t) (Gram t), hmul, Matrix.mul_zero, Matrix.trace_zero]

/-- Whenever `K` agrees with `finiteOptGain` on the closed-loop covariances `S_t` for all $t < N$
and `S₀` is symmetric, `closedLoopGramianTV A B K S₀ t` equals
`closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t` for all $t \le N$. -/
theorem closedLoopGramianTV_eq_of_opt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.IsSymm) (N : ℕ) (K : ℕ → Matrix m n ℝ)
    (hagree : ∀ t < N, K t * closedLoopGramianTV A B K S₀ t =
      finiteOptGain A B Q R QN N t * closedLoopGramianTV A B K S₀ t) :
    ∀ t ≤ N, closedLoopGramianTV A B K S₀ t =
      closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t := fun t htN ↦ by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t < N := Nat.lt_of_succ_le htN
    have iht := ih (Nat.le_of_lt ht)
    rw [closedLoopGramianTV_succ, closedLoopGramianTV_succ]
    exact closedLoopGramianTV_step_congr A B (K t) (finiteOptGain A B Q R QN N t) iht
      (isSymm_closedLoopGramianTV A B _ hS₀ t) (iht ▸ hagree t ht)

/-- Fixed-covariance uniqueness characterization for `finiteLqrCost`: `finiteLqrCost` equals the
optimal cost iff `K t * S^*_t = finiteOptGain A B Q R QN N t * S^*_t` for all $t < N$. -/
theorem finiteLqrCost_eq_opt_iff' (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K =
        finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) ↔
      ∀ t < N, K t * closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t =
        finiteOptGain A B Q R QN N t *
          closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t := by
  rw [finiteLqrCost_eq_opt_iff A B hQ hR hQN hS₀ N K]
  have hS₀symm : S₀.IsSymm := hS₀.isHermitian.isSymm
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · rw [← closedLoopGramianTV_eq_of_opt A B Q R QN hS₀symm N K h t (Nat.le_of_lt ht)]; exact h t ht
  · have hGram : ∀ s ≤ N, closedLoopGramianTV A B K S₀ s =
        closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ s := fun s hsN ↦ by
      induction s with
      | zero => rfl
      | succ s ih =>
        have hs : s < N := Nat.lt_of_succ_le hsN
        rw [closedLoopGramianTV_succ, closedLoopGramianTV_succ]
        exact closedLoopGramianTV_step_congr A B (K s) (finiteOptGain A B Q R QN N s)
          (ih (Nat.le_of_lt hs)) (isSymm_closedLoopGramianTV A B _ hS₀symm s) (h s hs)
    rw [hGram t (Nat.le_of_lt ht)]; exact h t ht

/-- Whenever `A` is invertible (`IsUnit A`), `R.PosDef`, and `P.PosSemidef`, the closed-loop
optimal transition matrix `A - B * Matrix.lqrGain A B R P` is invertible. -/
theorem isUnit_sub_mul_lqrGain [DecidableEq n] {A : Matrix n n ℝ} (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hA : IsUnit A) (hR : R.PosDef) (hP : P.PosSemidef) :
    IsUnit (A - B * Matrix.lqrGain A B R P) := by
  let S := Matrix.lqrControlHessian B R P
  have hS : IsUnit S := Matrix.isUnit_lqrControlHessian B hR hP
  have hfac : A - B * Matrix.lqrGain A B R P = (1 - B * S⁻¹ * Bᵀ * P) * A := by
    change A - B * (S⁻¹ * (Bᵀ * P * A)) = (1 - B * S⁻¹ * Bᵀ * P) * A
    rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hfac]
  refine IsUnit.mul ?_ hA
  let M : Matrix n n ℝ := 1 - B * S⁻¹ * Bᵀ * P
  let N : Matrix n n ℝ := 1 + B * R⁻¹ * Bᵀ * P
  have hNM : N * M = 1 := by
    have hSdef : S - Bᵀ * P * B = R := by dsimp only [S]; rw [Matrix.lqrControlHessian_def]; abel
    have h1 : B * R⁻¹ * ((S - Bᵀ * P * B) * S⁻¹) * Bᵀ * P = B * S⁻¹ * Bᵀ * P := by
      rw [hSdef]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R⁻¹ R (S⁻¹ * (Bᵀ * P)),
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit), Matrix.one_mul]
    have h2 : B * R⁻¹ * ((S - Bᵀ * P * B) * S⁻¹) * Bᵀ * P =
        B * R⁻¹ * Bᵀ * P - B * R⁻¹ * (Bᵀ * P * B) * S⁻¹ * Bᵀ * P := by
      rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    calc N * M
        = 1 - B * S⁻¹ * Bᵀ * P +
            (B * R⁻¹ * Bᵀ * P - B * R⁻¹ * (Bᵀ * P * B) * S⁻¹ * Bᵀ * P) := by
          simp only [M, N, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 := by rw [h2.symm.trans h1, sub_add_cancel]
  have hdet := congrArg Matrix.det hNM
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_exists_inv.mpr ⟨N.det, mul_comm M.det N.det ▸ hdet⟩)

/-- When `A` is invertible (`IsUnit A`) and `S₀.PosDef`, every closed-loop covariance matrix
`closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t` along the optimal policy is strictly
positive definite. -/
theorem posDef_closedLoopGramianTV_finiteOptGain [DecidableEq n]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN S₀ : Matrix n n ℝ} (hA : IsUnit A) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (hS₀ : S₀.PosDef) (N t : ℕ) :
    (closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t).PosDef := by
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    rw [closedLoopGramianTV_succ]
    set Gramt := closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t
    let Φ := A - B * finiteOptGain A B Q R QN N t
    have hΦ : IsUnit Φ := by
      dsimp only [Φ]; rw [finiteOptGain_apply]
      exact isUnit_sub_mul_lqrGain B hA hR (posSemidef_rdeMatrix A B hQ hR hQN N (t + 1))
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr
        (by simpa only [Matrix.transpose_transpose] using
          isSymm_transpose_mul_mul Φᵀ ih.isHermitian.isSymm))
      fun x hx ↦ ?_
    have hΦt_det : IsUnit Φᵀ.det := by
      rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hΦ
    have hx_ne : Φᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((Φᵀ)⁻¹ * Φᵀ) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hΦt_det]
        _ = (Φᵀ)⁻¹ *ᵥ (Φᵀ *ᵥ x) := (Matrix.mulVec_mulVec x (Φᵀ)⁻¹ Φᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hquad : x ⬝ᵥ ((Φ * Gramt * Φᵀ) *ᵥ x) = (Φᵀ *ᵥ x) ⬝ᵥ (Gramt *ᵥ (Φᵀ *ᵥ x)) := by
      rw [Matrix.mul_assoc Φ Gramt Φᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x Φ, Matrix.mulVec_transpose]
    simpa only [star_trivial, Φ, hquad] using ih.dotProduct_mulVec_pos hx_ne

/-- **Matrix-gain uniqueness of the finite-horizon optimal policy for invertible `A`**: when
`IsUnit A`, `Q.PosSemidef`, `R.PosDef`, `QN.PosSemidef`, and `S₀.PosDef`,
`finiteLqrCost A B Q R QN S₀ N K` attains its minimum if and only if
`K t = finiteOptGain A B Q R QN N t` for all $0 \le t < N$. -/
theorem finiteLqrCost_eq_opt_iff_of_isUnit [DecidableEq n]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN S₀ : Matrix n n ℝ} (hA : IsUnit A) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (hS₀ : S₀.PosDef) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K =
        finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) ↔
      ∀ t < N, K t = finiteOptGain A B Q R QN N t := by
  rw [finiteLqrCost_eq_opt_iff' A B hQ hR hQN hS₀.posSemidef N K]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ by rw [h t ht]⟩
  set GramStar := closedLoopGramianTV A B (finiteOptGain A B Q R QN N) S₀ t
  have hGram_det : IsUnit GramStar.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_closedLoopGramianTV_finiteOptGain B hA hQ hR hQN hS₀ N t).isUnit
  have hid : ∀ M : Matrix m n ℝ, (M * GramStar) * GramStar⁻¹ = M := fun M ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGram_det, Matrix.mul_one]
  rw [← hid (K t), h t ht, hid]

/-- **Almost-sure uniqueness of the optimal finite-horizon feedback control trajectory**: when
`x₀` has coordinatewise finite second moment and `Q.PosSemidef`, `R.PosDef`, `QN.PosSemidef`,
`finiteLqrStochasticCost μ x₀ A B Q R QN N K` attains its minimum if and only if
`timeVaryingFeedbackControl A B K (x₀ ω) t =
timeVaryingFeedbackControl A B (finiteOptGain A B Q R QN N) (x₀ ω) t` for `μ`-a.e. `ω` and all
$0 \le t < N$. -/
theorem finiteLqrStochasticCost_eq_opt_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x₀ : Ω → n → ℝ} (hX : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrStochasticCost μ x₀ A B Q R QN N K =
        finiteLqrStochasticCost μ x₀ A B Q R QN N (finiteOptGain A B Q R QN N) ↔
      ∀ t < N, ∀ᵐ ω ∂μ,
        timeVaryingFeedbackControl A B K (x₀ ω) t =
          timeVaryingFeedbackControl A B (finiteOptGain A B Q R QN N) (x₀ ω) t := by
  classical
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · let S₀ := ProbabilityTheory.vecSecondMoment μ x₀
    rw [finiteLqrStochasticCost_eq_finiteLqrCost hX A B Q R QN rfl N K,
      finiteLqrStochasticCost_eq_finiteLqrCost hX A B Q R QN rfl N (finiteOptGain A B Q R QN N),
      finiteLqrCost_eq_opt_iff A B hQ hR hQN (ProbabilityTheory.posSemidef_vecSecondMoment hX) N K]
      at heq
    have hae_gain : ∀ t < N, ∀ᵐ ω ∂μ,
        K t *ᵥ closedLoopStateTV A B K (x₀ ω) t =
          finiteOptGain A B Q R QN N t *ᵥ closedLoopStateTV A B K (x₀ ω) t := fun t ht ↦ by
      let Δ := K t - finiteOptGain A B Q R QN N t
      let f : Ω → ℝ := fun ω ↦
        closedLoopStateTV A B K (x₀ ω) t ⬝ᵥ ((Δᵀ * Δ) *ᵥ closedLoopStateTV A B K (x₀ ω) t)
      have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
        simpa only [f, star_trivial, Matrix.mul_one] using
          (posSemidef_transpose_mul_mul Δ Matrix.PosDef.one.posSemidef).dotProduct_mulVec_nonneg
            (closedLoopStateTV A B K (x₀ ω) t)
      have hf_zero : ∫ ω, f ω ∂μ = 0 := by
        rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment
            (Δᵀ * Δ) (closedLoopStateTV_memLp hX A B K t),
          vecSecondMoment_closedLoopStateTV hX A B K t,
          Matrix.mul_assoc Δᵀ Δ (closedLoopGramianTV A B K S₀ t),
          show Δ * closedLoopGramianTV A B K S₀ t = 0 by
            dsimp only [Δ]; rw [Matrix.sub_mul, sub_eq_zero]; exact heq t ht,
          Matrix.mul_zero, Matrix.trace_zero]
      refine ((integral_eq_zero_iff_of_nonneg hf_nn
        (integrable_quad_closedLoopStateTV hX A B K t (Δᵀ * Δ))).mp hf_zero).mono fun ω hω ↦ ?_
      have hquad : (Δ *ᵥ closedLoopStateTV A B K (x₀ ω) t) ⬝ᵥ
          ((1 : Matrix m m ℝ) *ᵥ (Δ *ᵥ closedLoopStateTV A B K (x₀ ω) t)) = 0 := by
        have h1 : (Δ *ᵥ closedLoopStateTV A B K (x₀ ω) t) ⬝ᵥ
            (Δ *ᵥ closedLoopStateTV A B K (x₀ ω) t) = f ω := by
          dsimp only [f]
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ Δᵀ, Matrix.vecMul_transpose]
        simpa [hω] using h1
      have hΔx : Δ *ᵥ closedLoopStateTV A B K (x₀ ω) t = 0 :=
        (Matrix.PosDef.one : (1 : Matrix m m ℝ).PosDef).mulVec_injective (by
          simpa using (Matrix.PosDef.one : (1 : Matrix m m ℝ).PosDef).posSemidef
            |>.dotProduct_mulVec_zero_iff.mp (by simpa using hquad))
      dsimp only [Δ] at hΔx; rwa [Matrix.sub_mulVec, sub_eq_zero] at hΔx
    have hall_ae := ae_forall_lt_of_forall_ae hae_gain
    intro t ht
    refine hall_ae.mono fun ω hω ↦ ?_
    have htraj : ∀ s ≤ t, closedLoopStateTV A B K (x₀ ω) s =
        closedLoopStateTV A B (finiteOptGain A B Q R QN N) (x₀ ω) s := fun s hst ↦ by
      induction s with
      | zero => rfl
      | succ s ih =>
        have hs_lt : s < t := Nat.lt_of_succ_le hst
        rw [closedLoopStateTV_succ, closedLoopStateTV_succ, ih hs_lt.le,
          Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← ih hs_lt.le, hω s (lt_trans hs_lt ht)]
    rw [timeVaryingFeedbackControl_apply, timeVaryingFeedbackControl_apply,
      ← htraj t le_rfl, hω t ht]
  · have hall_ae := ae_forall_lt_of_forall_ae hae
    rw [finiteLqrStochasticCost_eq_integral_lqrFiniteCost,
      finiteLqrStochasticCost_eq_integral_lqrFiniteCost]
    refine integral_congr_ae (hall_ae.mono fun ω hω ↦ ?_)
    have htraj : ∀ t ≤ N,
        Matrix.controlTrajectory A B (x₀ ω) (timeVaryingFeedbackControl A B K (x₀ ω)) t =
          Matrix.controlTrajectory A B (x₀ ω)
            (timeVaryingFeedbackControl A B (finiteOptGain A B Q R QN N) (x₀ ω)) t :=
      fun t htN ↦ Matrix.controlTrajectory_congr fun j hj ↦ hω j (lt_of_lt_of_le hj htN)
    dsimp only
    rw [Matrix.lqrFiniteCost_def, Matrix.lqrFiniteCost_def, htraj N le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htN : t < N := Finset.mem_range.mp ht
    rw [htraj t htN.le, hω t htN]

/-- **Singular-plant counterexample to bare matrix-gain uniqueness in finite-horizon LQR**: on
`Fin 1` with `N = 2` and `(A, B, Q, R, QN, S₀) = (0, 1, 1, 1, 1, 1)`, the non-optimal gain
`K t := if t = 0 then 0 else 1` attains the optimal cost while
`K 1 ≠ finiteOptGain A B Q R QN 2 1`. -/
theorem exists_nonunique_finiteOptGain_singular_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ K : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
      Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef ∧ QN.PosSemidef ∧ S₀.PosDef ∧
        finiteLqrCost A B Q R QN S₀ 2 K =
          finiteLqrCost A B Q R QN S₀ 2 (finiteOptGain A B Q R QN 2) ∧
        K 1 ≠ finiteOptGain A B Q R QN 2 1 := by
  intro A B Q R QN S₀
  let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then 0 else 1
  have hstab : Matrix.IsStabilizable A B := ⟨0, by simpa [A] using
    (Matrix.isSchurStable_zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsSchurStable)⟩
  have hopt_gain : ∀ t : ℕ, finiteOptGain A B Q R QN 2 t = 0 := fun t ↦ by
    simp [finiteOptGain_apply, Matrix.lqrGain_def, A]
  have hcost_eq : finiteLqrCost A B Q R QN S₀ 2 K =
      finiteLqrCost A B Q R QN S₀ 2 (finiteOptGain A B Q R QN 2) := by
    rw [finiteLqrCost_eq_opt_iff A B Matrix.PosDef.one.posSemidef Matrix.PosDef.one
      Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef 2 K]
    intro t ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [hopt_gain 0]; simp [K]
    · simp [closedLoopGramianTV_succ, A, K]
  refine ⟨K, hstab, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef,
    Matrix.PosDef.one, hcost_eq, ?_⟩
  rw [hopt_gain 1]; simp [K]

end FiniteHorizonOptimality

end FiniteHorizonLQR

/-! ### Non-Vacuity Intended-Domain Witness for Section 2 LQR -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness for Section 2 LQR**: exhibits an explicit 2D
non-diagonal open-loop unstable (`¬ A.IsSchurStable`), stabilizable LQR system
`(A, B, Q, R, QN, S₀)` with `Q.PosDef`, `R.PosDef`, `QN.PosDef`, `(QN - Pstar).PosSemidef`,
`S₀.PosDef`, `Pstar.PosDef`, `Kstar ∈ stabilizingPolicies A B`, and strict suboptimality of
non-optimal gains for both infinite-horizon and finite-horizon LQR. -/
theorem exists_formulation_lqr_witness :
    ∃ (A B Q R QN S₀ Pstar : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ A.IsSchurStable ∧
      Matrix.IsStabilizable A B ∧
      Q.PosDef ∧ R.PosDef ∧ QN.PosDef ∧ (QN - Pstar).PosSemidef ∧ S₀.PosDef ∧
      Pstar.PosDef ∧ Matrix.riccatiStep A B Q R Pstar = Pstar ∧
      Matrix.lqrGain A B R Pstar ∈ stabilizingPolicies A B ∧
      (∃ K ∈ stabilizingPolicies A B,
        infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) < infLqrCost A B Q R S₀ K) ∧
      (∃ K : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
        finiteLqrCost A B Q R QN S₀ 2 (finiteOptGain A B Q R QN 2) <
          finiteLqrCost A B Q R QN S₀ 2 K) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 0, 5 / 4]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![53 / 64, -1 / 16; -1 / 16, 5 / 64]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]
  let Pstar : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]
  let QN : Matrix (Fin 2) (Fin 2) ℝ := !![3, -1; -1, 3]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hQ : Q.PosDef := posDef_fin_two_symm (by norm_num) (by norm_num)
  have hR : R.PosDef := posDef_fin_two_symm (by norm_num) (by norm_num)
  have hP : Pstar.PosDef := posDef_fin_two_symm (by norm_num) (by norm_num)
  have hQN : QN.PosDef := posDef_fin_two_symm (by norm_num) (by norm_num)
  have hS₀ : S₀.PosDef := posDef_fin_two_symm (by norm_num) (by norm_num)
  have hQN_sub : (QN - Pstar).PosSemidef := by
    rw [show QN - Pstar = 1 by ext i j; fin_cases i <;> fin_cases j <;> norm_num [QN, Pstar]]
    exact Matrix.PosDef.one.posSemidef
  have hS_inv : (Matrix.lqrControlHessian B R Pstar)⁻¹ = !![1 / 4, 0; 0, 1 / 4] :=
    Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.lqrControlHessian_def, B, R, Pstar, Matrix.mul_apply])
  have hdare : Matrix.riccatiStep A B Q R Pstar = Pstar := by
    rw [Matrix.riccatiStep_def, hS_inv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Q, Pstar, Matrix.mul_apply]
  have hKstar_stab := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hP.posSemidef hdare
  have hA_unstable : ¬ A.IsSchurStable := by
    intro hschur
    have h00 : ∀ k : ℕ, (A ^ k) 0 0 = (5 / 4 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, show A 1 0 = 0 by norm_num [A],
          show A 0 0 = 5 / 4 by norm_num [A], mul_zero, add_zero, pow_succ]
    have htend : Tendsto (fun k : ℕ ↦ (A ^ k) 0 0) atTop (𝓝 0) := by
      simpa using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hschur) 0) 0
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds (htend.congr h00)
      fun _ ↦ one_le_pow₀ (by norm_num)]
  have hinf_strict : ∃ K ∈ stabilizingPolicies A B,
      infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) < infLqrCost A B Q R S₀ K := by
    let Kdb : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, -1; 0, 5 / 4]
    have hKdb_stab : Kdb ∈ stabilizingPolicies A B := by
      rw [mem_stabilizingPolicies_iff, show A - B * Kdb = 0 by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Kdb, Matrix.mul_apply]]
      exact Matrix.isSchurStable_zero
    have hKdb_ne : Kdb ≠ Matrix.lqrGain A B R Pstar := fun heq ↦ by
      have h00 := congrFun (congrFun heq 0) 0
      rw [Matrix.lqrGain_def, hS_inv] at h00
      norm_num [A, B, Pstar, Kdb, Matrix.mul_apply] at h00
    refine ⟨Kdb, hKdb_stab, lt_of_le_of_ne
      (infLqrCost_opt_le hQ hR hS₀.posSemidef hP hdare hKdb_stab) fun heq ↦
        hKdb_ne ((infLqrCost_eq_opt_iff hQ hR hS₀ hP hdare hKdb_stab).mp heq.symm)⟩
  have hfin_strict : ∃ K : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      finiteLqrCost A B Q R QN S₀ 2 (finiteOptGain A B Q R QN 2) <
        finiteLqrCost A B Q R QN S₀ 2 K := by
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by
      rw [show A.det = 25 / 16 by norm_num [A, Matrix.det_fin_two]]
      exact IsUnit.mk0 _ (by norm_num))
    let Kzero : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    have hne : Kzero 0 ≠ finiteOptGain A B Q R QN 2 0 := fun heq ↦ by
      have hP1 := posDef_rdeMatrix A B hQ hR hQN.posSemidef (by omega : 1 < 2)
      have hS1_inv := Matrix.isUnit_nonsing_inv_iff.mpr
        (Matrix.isUnit_lqrControlHessian B hR hP1.posSemidef)
      have hBt_unit : IsUnit Bᵀ := (Matrix.isUnit_iff_isUnit_det Bᵀ).mpr (by
        rw [Matrix.det_transpose, show B.det = 1 by norm_num [B, Matrix.det_fin_two]]
        exact isUnit_one)
      have hgain_unit : IsUnit (finiteOptGain A B Q R QN 2 0) := by
        rw [finiteOptGain_apply, Matrix.lqrGain_def, show (0 + 1 : ℕ) = 1 from rfl]
        exact hS1_inv.mul ((hBt_unit.mul hP1.isUnit).mul hA_unit)
      rw [← heq] at hgain_unit
      have hdet0 := (Matrix.isUnit_iff_isUnit_det (Kzero 0)).mp hgain_unit
      rw [show (Kzero 0).det = 0 by simp [Kzero]] at hdet0
      exact not_isUnit_zero hdet0
    refine ⟨Kzero, lt_of_le_of_ne
      (finiteLqrCost_opt_le A B hQ.posSemidef hR hQN.posSemidef hS₀.posSemidef 2 Kzero)
      fun heq ↦ hne ((finiteLqrCost_eq_opt_iff_of_isUnit B hA_unit hQ.posSemidef hR
        hQN.posSemidef hS₀ 2 Kzero).mp heq.symm 0 (by omega))⟩
  exact ⟨A, B, Q, R, QN, S₀, Pstar, hA_unstable, ⟨_, hKstar_stab⟩, hQ, hR, hQN, hQN_sub, hS₀,
    hP, hdare, hKstar_stab, hinf_strict, hfin_strict⟩

end NonVacuityWitness

end Papers.arxiv_2302_13144
