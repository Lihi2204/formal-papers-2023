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
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.FiniteHorizonFormulation
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Control.Riccati.FiniteHorizon
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 2.2 Policy-Gradient Optimization Landscape for Finite-Horizon LQR

Formalization of the Section 2.2 finite-horizon LQR policy-gradient landscape properties stated in
`formulation.tex`, line 45 (`arXiv:2302.13144`, Jan. 2024 revision):
1. **Backward closed-loop value matrices & exact policy gradient**: `finiteClosedLoopValueBack`,
   `finiteClosedLoopValue`, `finiteLqrCost_eq_trace_finiteClosedLoopValue`, `finiteLqrGrad`,
   `finiteLqrCost_sub_eq_sum_trace`, `extendFinPolicies`, and `hasFDerivAt_finiteLqrCost`.
2. **Global gradient domination without Schur stability**:
   `finiteLqrCost_sub_opt_le_sum_sq_excess`, `posDef_closedLoopGramianTV_of_isUnit`,
   `finiteLqrCost_sub_opt_le_sum_sq_norm_grad`,
   `finiteLqrCost_sub_opt_le_sum_sq_norm_grad_of_isUnit`, and
   `finiteLqrGrad_eq_zero_iff_of_posDef`.
3. **Nonconvexity of the finite-horizon LQR objective**:
   `exists_not_convexOn_finiteLqrCost_fin_two`.

## Main declarations

- `Papers.arxiv_2302_13144.finiteClosedLoopValueBack`,
  `Papers.arxiv_2302_13144.finiteClosedLoopValue`,
  `Papers.arxiv_2302_13144.finiteLqrCost_eq_trace_finiteClosedLoopValue`,
  `Papers.arxiv_2302_13144.finiteLqrGrad`,
  `Papers.arxiv_2302_13144.finiteLqrCost_sub_eq_sum_trace`,
  `Papers.arxiv_2302_13144.extendFinPolicies`,
  `Papers.arxiv_2302_13144.hasFDerivAt_finiteLqrCost`,
  `Papers.arxiv_2302_13144.finiteLqrCost_sub_opt_le_sum_sq_excess`,
  `Papers.arxiv_2302_13144.posDef_closedLoopGramianTV_of_isUnit`,
  `Papers.arxiv_2302_13144.finiteLqrCost_sub_opt_le_sum_sq_norm_grad`,
  `Papers.arxiv_2302_13144.finiteLqrCost_sub_opt_le_sum_sq_norm_grad_of_isUnit`,
  `Papers.arxiv_2302_13144.finiteLqrGrad_eq_zero_iff_of_posDef`,
  `Papers.arxiv_2302_13144.exists_not_convexOn_finiteLqrCost_fin_two`.

## Source correspondence

In `formulation.tex` (`arXiv:2302.13144`, Section 2.2, line 45):
nonconvexity and gradient domination of the finite-horizon LQR problem `\eqref{eqn:finite_LQR}`
(Eq. `(2.7)`) without requiring the infinite-horizon stability constraint `\eqref{eqn:ck}`.

## Formalization Notes

None.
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

private lemma isHermitian_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    (c • (1 : Matrix n n ℝ)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : i = j <;> simp [h, eq_comm]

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
  exact Finset.sum_nonneg fun _ _ ↦ (posSemidef_transpose_mul_mul C h₁).diag_nonneg

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

end PrivateHelpers

section ValueAndDiff

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Reverse-indexed finite-horizon closed-loop value matrix $P_{N-k}^K$ initialized at
`0 ↦ QN` under a time-varying feedback policy sequence `K : ℕ → Matrix m n ℝ`. -/
def finiteClosedLoopValueBack (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) : ℕ → Matrix n n ℝ
  | 0 => QN
  | k + 1 =>
      Matrix.lyapunovStep A B Q R (K (N - (k + 1)))
        (finiteClosedLoopValueBack A B Q R QN N K k)

/-- Structural recursion characterization of `finiteClosedLoopValueBack`. -/
theorem finiteClosedLoopValueBack_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteClosedLoopValueBack A B Q R QN N K =
      Nat.rec QN (fun k Pk ↦ Matrix.lyapunovStep A B Q R (K (N - (k + 1))) Pk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [finiteClosedLoopValueBack, ih]

/-- Base value `finiteClosedLoopValueBack A B Q R QN N K 0 = QN`. -/
@[simp, grind =] lemma finiteClosedLoopValueBack_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (K : ℕ → Matrix m n ℝ) :
    finiteClosedLoopValueBack A B Q R QN N K 0 = QN := rfl

/-- Step relation for `finiteClosedLoopValueBack`. -/
@[simp, grind =] lemma finiteClosedLoopValueBack_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (K : ℕ → Matrix m n ℝ) (k : ℕ) :
    finiteClosedLoopValueBack A B Q R QN N K (k + 1) =
      Matrix.lyapunovStep A B Q R (K (N - (k + 1)))
        (finiteClosedLoopValueBack A B Q R QN N K k) := rfl

/-- Symmetry of `finiteClosedLoopValueBack A B Q R QN N K k` for symmetric `Q`, `R`, `QN`. -/
theorem isSymm_finiteClosedLoopValueBack (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (k : ℕ) :
    (finiteClosedLoopValueBack A B Q R QN N K k).IsSymm := by
  induction k with
  | zero => exact hQN
  | succ k ih =>
    rw [finiteClosedLoopValueBack_succ, Matrix.lyapunovStep_def]
    exact ((isSymm_transpose_mul_mul _ ih).add (isSymm_transpose_mul_mul _ hR)).add hQ

/-- Positive semidefiniteness of `finiteClosedLoopValueBack` for PSD `Q`, `R`, `QN`. -/
theorem posSemidef_finiteClosedLoopValueBack (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hQN : QN.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (k : ℕ) :
    (finiteClosedLoopValueBack A B Q R QN N K k).PosSemidef := by
  induction k with
  | zero => exact hQN
  | succ k ih =>
    rw [finiteClosedLoopValueBack_succ, Matrix.lyapunovStep_def]
    exact ((posSemidef_transpose_mul_mul _ ih).add (posSemidef_transpose_mul_mul _ hR)).add hQ

/-- Forward-indexed finite-horizon closed-loop value matrix $P_t^K$ at stage $t$ on horizon
$N$ under feedback policy sequence `K`. -/
def finiteClosedLoopValue (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    Matrix n n ℝ :=
  finiteClosedLoopValueBack A B Q R QN N K (N - t)

/-- Definitional formula for `finiteClosedLoopValue`. -/
theorem finiteClosedLoopValue_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    finiteClosedLoopValue A B Q R QN N K t =
      finiteClosedLoopValueBack A B Q R QN N K (N - t) := rfl

/-- Evaluation lemma for `finiteClosedLoopValue`. -/
@[simp, grind =] lemma finiteClosedLoopValue_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    finiteClosedLoopValue A B Q R QN N K t =
      finiteClosedLoopValueBack A B Q R QN N K (N - t) := rfl

/-- Terminal boundary condition `finiteClosedLoopValue A B Q R QN N K N = QN`. -/
theorem finiteClosedLoopValue_self (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteClosedLoopValue A B Q R QN N K N = QN := by
  simp [finiteClosedLoopValue_apply]

/-- Terminal boundary condition `finiteClosedLoopValue A B Q R QN N K t = QN` for $t \ge N$. -/
theorem finiteClosedLoopValue_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) {N t : ℕ} (ht : N ≤ t)
    (K : ℕ → Matrix m n ℝ) :
    finiteClosedLoopValue A B Q R QN N K t = QN := by
  rw [finiteClosedLoopValue_apply, Nat.sub_eq_zero_of_le ht, finiteClosedLoopValueBack_zero]

/-- One-step backward Lyapunov recursion for `finiteClosedLoopValue` at $t < N$. -/
theorem finiteClosedLoopValue_step (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) {N t : ℕ} (ht : t < N)
    (K : ℕ → Matrix m n ℝ) :
    finiteClosedLoopValue A B Q R QN N K t =
      Matrix.lyapunovStep A B Q R (K t) (finiteClosedLoopValue A B Q R QN N K (t + 1)) := by
  rw [finiteClosedLoopValue_apply, finiteClosedLoopValue_apply,
    show N - t = (N - (t + 1)) + 1 by omega, finiteClosedLoopValueBack_succ,
    show N - ((N - (t + 1)) + 1) = t by omega]

/-- Symmetry of `finiteClosedLoopValue` for symmetric `Q`, `R`, `QN`. -/
theorem isSymm_finiteClosedLoopValue (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    (finiteClosedLoopValue A B Q R QN N K t).IsSymm :=
  isSymm_finiteClosedLoopValueBack A B hQ hR hQN N K (N - t)

/-- Positive semidefiniteness of `finiteClosedLoopValue` for PSD `Q`, `R`, `QN`. -/
theorem posSemidef_finiteClosedLoopValue (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hQN : QN.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    (finiteClosedLoopValue A B Q R QN N K t).PosSemidef :=
  posSemidef_finiteClosedLoopValueBack A B hQ hR hQN N K (N - t)

private lemma closedLoopGramianTV_shift_one' (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (S₀ : Matrix n n ℝ) (s : ℕ) :
    closedLoopGramianTV A B K S₀ (s + 1) =
      closedLoopGramianTV A B (fun r ↦ K (r + 1)) ((A - B * K 0) * S₀ * (A - B * K 0)ᵀ) s := by
  induction s with
  | zero => simp [closedLoopGramianTV_succ, closedLoopGramianTV_zero]
  | succ s ih => rw [closedLoopGramianTV_succ, ih, closedLoopGramianTV_succ]

private lemma finiteLqrCost_shift_one' (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (k : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ (k + 1) K =
      ((Q + (K 0)ᵀ * R * K 0) * S₀).trace +
        finiteLqrCost A B Q R QN ((A - B * K 0) * S₀ * (A - B * K 0)ᵀ) k (fun r ↦ K (r + 1)) := by
  rw [finiteLqrCost_def, finiteLqrCost_def, Finset.sum_range_succ']
  simp_rw [closedLoopGramianTV_zero, closedLoopGramianTV_shift_one']; ring

private lemma trace_lyapunovStep_mul' (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (P S₀ : Matrix n n ℝ) :
    ((Q + Kᵀ * R * K) * S₀).trace + (P * ((A - B * K) * S₀ * (A - B * K)ᵀ)).trace =
      (Matrix.lyapunovStep A B Q R K P * S₀).trace := by
  rw [Matrix.lyapunovStep_def, ← Matrix.mul_assoc P, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.trace_add]; abel

private lemma finiteLqrCost_tail_eq_trace_back (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    ∀ k ≤ N, ∀ S₀ : Matrix n n ℝ,
      finiteLqrCost A B Q R QN S₀ k (fun s ↦ K (N - k + s)) =
        (finiteClosedLoopValueBack A B Q R QN N K k * S₀).trace := by
  intro k; induction k with
  | zero => intro _ S₀; rw [finiteLqrCost_zero, finiteClosedLoopValueBack_zero]
  | succ k ih =>
    intro hkN S₀; rw [finiteLqrCost_shift_one']
    have hshift : (fun r ↦ K (N - (k + 1) + (r + 1))) = fun r ↦ K (N - k + r) := by
      ext r i j; congr 1; omega
    rw [hshift, ih (Nat.le_of_succ_le hkN), finiteClosedLoopValueBack_succ, Nat.add_zero,
      trace_lyapunovStep_mul']

/-- Exact trace representation `finiteLqrCost A B Q R QN S₀ N K = (P₀^K * S₀).trace`. -/
theorem finiteLqrCost_eq_trace_finiteClosedLoopValue (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ)
    (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K =
      (finiteClosedLoopValue A B Q R QN N K 0 * S₀).trace := by
  have hK : (fun s ↦ K (N - N + s)) = K := by ext s i j; simp
  have h := finiteLqrCost_tail_eq_trace_back A B Q R QN N K N le_rfl S₀
  rwa [hK, show finiteClosedLoopValueBack A B Q R QN N K N =
    finiteClosedLoopValue A B Q R QN N K 0 from rfl] at h

/-- Stage-$t$ policy gradient of `finiteLqrCost`:
`∇_{K_t} J(K) = 2 ((R + Bᵀ P_{t+1}^K B) K_t - Bᵀ P_{t+1}^K A) S_t^K` for $t < N$, else `0`. -/
def finiteLqrGrad (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    Matrix m n ℝ :=
  if t < N then
    (2 : ℝ) •
      (((R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * B) * K t -
        Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * A) *
          closedLoopGramianTV A B K S₀ t)
  else 0

/-- Definitional formula for `finiteLqrGrad`. -/
theorem finiteLqrGrad_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    finiteLqrGrad A B Q R QN S₀ N K t =
      if t < N then
        (2 : ℝ) •
          (((R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * B) * K t -
            Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * A) *
              closedLoopGramianTV A B K S₀ t)
      else 0 := rfl

/-- Evaluation lemma for `finiteLqrGrad` when `t < N`. -/
@[simp, grind =] lemma finiteLqrGrad_apply_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) {N t : ℕ} (ht : t < N)
    (K : ℕ → Matrix m n ℝ) :
    finiteLqrGrad A B Q R QN S₀ N K t =
      (2 : ℝ) •
        (((R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * B) * K t -
          Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * A) *
            closedLoopGramianTV A B K S₀ t) := by
  simp [finiteLqrGrad, ht]

/-- **Finite-horizon LQR cost-difference lemma**: for symmetric `Q`, `R`, `QN`, `S₀` and any
policy sequences `K, K' : ℕ → Matrix m n ℝ`, `J(K') - J(K)` equals the exact first-plus-second-order
trace expansion summed over $0 \le t < N$ against the closed-loop covariances $S_t^{K'}$. -/
theorem finiteLqrCost_sub_eq_sum_trace (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm) (hS₀ : S₀.IsSymm)
    (N : ℕ) (K K' : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K' - finiteLqrCost A B Q R QN S₀ N K =
      ∑ t ∈ Finset.range N,
        (2 * ((K' t - K t)ᵀ *
            ((R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * B) * K t -
              Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * A) *
            closedLoopGramianTV A B K' S₀ t).trace +
          ((K' t - K t)ᵀ * (R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * B) *
            (K' t - K t) * closedLoopGramianTV A B K' S₀ t).trace) := by
  let P := finiteClosedLoopValue A B Q R QN N K
  let Gram' := closedLoopGramianTV A B K' S₀
  have htele : ∀ M ≤ N,
      (∑ t ∈ Finset.range M, ((P (t + 1) * Gram' (t + 1)).trace - (P t * Gram' t).trace)) =
        (P M * Gram' M).trace - (P 0 * Gram' 0).trace := fun M _ ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le ‹_›)]; ring
  have hP0 : (P 0 * S₀).trace =
      (QN * Gram' N).trace -
        ∑ t ∈ Finset.range N, ((P (t + 1) * Gram' (t + 1)).trace - (P t * Gram' t).trace) := by
    have h := htele N le_rfl
    change (∑ t ∈ Finset.range N, _) = (P N * Gram' N).trace - (P 0 * S₀).trace at h
    rw [show P N = QN from finiteClosedLoopValue_self A B Q R QN N K] at h
    linarith
  have hdiff : finiteLqrCost A B Q R QN S₀ N K' - finiteLqrCost A B Q R QN S₀ N K =
      ∑ t ∈ Finset.range N,
        ((Q + (K' t)ᵀ * R * K' t + (A - B * K' t)ᵀ * P (t + 1) * (A - B * K' t) - P t) *
          Gram' t).trace := by
    rw [finiteLqrCost_def, finiteLqrCost_eq_trace_finiteClosedLoopValue A B Q R QN S₀ N K]
    change (∑ t ∈ Finset.range N, ((Q + (K' t)ᵀ * R * K' t) * Gram' t).trace) +
      (QN * Gram' N).trace - (P 0 * S₀).trace = _
    rw [hP0, add_sub_assoc, sub_sub_cancel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hnext : (P (t + 1) * Gram' (t + 1)).trace =
        ((A - B * K' t)ᵀ * P (t + 1) * (A - B * K' t) * Gram' t).trace := by
      dsimp only [Gram']
      rw [closedLoopGramianTV_succ, ← Matrix.mul_assoc (P (t + 1)) ((A - B * K' t) * _) _,
        Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    rw [hnext, ← Matrix.trace_sub, ← Matrix.trace_add, ← Matrix.sub_mul, ← Matrix.add_mul,
      add_sub_assoc]
  rw [hdiff]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htN : t < N := Finset.mem_range.mp ht
  set Pt := P t; set Pnext := P (t + 1)
  set M := A - B * K t; set M' := A - B * K' t; set Δ := K' t - K t
  set E := (R + Bᵀ * Pnext * B) * K t - Bᵀ * Pnext * A
  set H := R + Bᵀ * Pnext * B
  have hPnext_symm : Pnext.IsSymm := isSymm_finiteClosedLoopValue A B hQ hR hQN N K (t + 1)
  have hGram'_symm : (Gram' t).IsSymm := isSymm_closedLoopGramianTV A B K' hS₀ t
  have hPt_eq : Pt = Q + (K t)ᵀ * R * K t + Mᵀ * Pnext * M := by
    dsimp only [Pt, Pnext, M, P]
    rw [finiteClosedLoopValue_step A B Q R QN htN K, Matrix.lyapunovStep_def]; abel
  have hK'eq : K' t = K t + Δ := by dsimp only [Δ]; abel
  have hM'eq : M' = M - B * Δ := by dsimp only [M', M, Δ]; rw [Matrix.mul_sub]; abel
  have hE_eq : E = R * K t - Bᵀ * Pnext * M := by
    dsimp only [E, M]; simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hE_tr : Eᵀ = (K t)ᵀ * R - Mᵀ * Pnext * B := by
    dsimp only [E]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hR.eq, hPnext_symm.eq]
    dsimp only [M]; simp only [Matrix.mul_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hquad : Q + (K' t)ᵀ * R * K' t + M'ᵀ * Pnext * M' - Pt =
      Δᵀ * E + Eᵀ * Δ + Δᵀ * H * Δ := by
    have h1 : Q + (K' t)ᵀ * R * K' t + M'ᵀ * Pnext * M' - Pt =
        ((K' t)ᵀ * R * K' t - (K t)ᵀ * R * K t) + (M'ᵀ * Pnext * M' - Mᵀ * Pnext * M) := by
      rw [hPt_eq]; abel
    rw [h1, hK'eq, hM'eq]
    nth_rewrite 1 [hE_eq]; rw [hE_tr]; dsimp only [H]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have htr_sym : (Eᵀ * Δ * Gram' t).trace = (Δᵀ * E * Gram' t).trace := by
    calc (Eᵀ * Δ * Gram' t).trace
        = ((Eᵀ * Δ * Gram' t)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((Gram' t)ᵀ * Δᵀ * Eᵀᵀ).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Gram' t * (Δᵀ * E)).trace := by
          rw [hGram'_symm.eq, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Δᵀ * E * Gram' t).trace := Matrix.trace_mul_comm (Gram' t) (Δᵀ * E)
  change ((Q + (K' t)ᵀ * R * K' t + M'ᵀ * Pnext * M' - Pt) * Gram' t).trace = _
  rw [hquad]; simp only [Matrix.add_mul, Matrix.trace_add]; rw [htr_sym]
  simp only [Matrix.mul_assoc]; ring

end ValueAndDiff

section ExtendFinPoliciesSection

variable {n m : Type*}

/-- Lift a `Fin N`-indexed finite-horizon feedback policy tuple to `ℕ → Matrix m n ℝ`. -/
def extendFinPolicies (N : ℕ) (K : Fin N → Matrix m n ℝ) (t : ℕ) : Matrix m n ℝ :=
  if h : t < N then K ⟨t, h⟩ else 0

/-- Definitional formula for `extendFinPolicies`. -/
theorem extendFinPolicies_def (N : ℕ) (K : Fin N → Matrix m n ℝ) (t : ℕ) :
    extendFinPolicies N K t = if h : t < N then K ⟨t, h⟩ else 0 := rfl

/-- Evaluation of `extendFinPolicies` at index `t < N`. -/
@[simp, grind =] lemma extendFinPolicies_apply_lt {N : ℕ} (K : Fin N → Matrix m n ℝ)
    {t : ℕ} (ht : t < N) :
    extendFinPolicies N K t = K ⟨t, ht⟩ := by simp [extendFinPolicies, ht]

private lemma extendFinPolicies_add {N : ℕ} (K H : Fin N → Matrix m n ℝ) (t : ℕ) :
    extendFinPolicies N (K + H) t = extendFinPolicies N K t + extendFinPolicies N H t := by
  by_cases ht : t < N
  · simp [extendFinPolicies, ht]
  · simp [extendFinPolicies, ht]

end ExtendFinPoliciesSection

section FrobeniusLandscape

open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma frobenius_norm_transpose {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℝ) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

private lemma trace_transpose_mul_norm_le {a b : Type*} [Fintype a] [Fintype b]
    (X Y : Matrix a b ℝ) : ‖(Xᵀ * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [show (Xᵀ * Y).trace = ⟪X, Y⟫_ℝ by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]]
  exact abs_real_inner_le_norm X Y

private lemma closedLoopGramianTV_extend_eps (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S₀ : Matrix n n ℝ) (N : ℕ) (K : Fin N → Matrix m n ℝ) (t : ℕ) :
    ∀ ε > 0, ∃ δ > 0, ∀ H : Fin N → Matrix m n ℝ, ‖H‖ < δ →
      ‖closedLoopGramianTV A B (extendFinPolicies N (K + H)) S₀ t -
        closedLoopGramianTV A B (extendFinPolicies N K) S₀ t‖ ≤ ε := by
  induction t with
  | zero =>
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [closedLoopGramianTV_zero, hε.le]⟩
  | succ t ih =>
    intro ε hε
    let S := closedLoopGramianTV A B (extendFinPolicies N K) S₀ t
    let M₀ := A - B * extendFinPolicies N K t
    let C₁ : ℝ := (‖S‖ + 1) * (‖M₀‖ + 1) * ‖B‖ + ‖M₀‖ * ‖S‖ * ‖B‖ + 1
    let C₂ : ℝ := ‖M₀‖ * (‖M₀‖ + 1) + 1
    have hC₁ : 0 < C₁ := by positivity
    have hC₂ : 0 < C₂ := by positivity
    obtain ⟨δ₁, hδ₁, hih⟩ := ih (min 1 (ε / (2 * C₂))) (lt_min zero_lt_one (by positivity))
    refine ⟨min (min δ₁ (1 / (‖B‖ + 1))) (ε / (2 * C₁)),
      lt_min (lt_min hδ₁ (by positivity)) (by positivity), fun H hH ↦ ?_⟩
    have hHδ₁ : ‖H‖ < δ₁ := hH.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hHB1 : ‖B‖ * ‖H‖ ≤ 1 := by
      have h1 : ‖H‖ < 1 / (‖B‖ + 1) := hH.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc ‖B‖ * ‖H‖ ≤ (‖B‖ + 1) * ‖H‖ := by gcongr; linarith
        _ ≤ (‖B‖ + 1) * (1 / (‖B‖ + 1)) := mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ = 1 := mul_div_cancel₀ _ (by positivity)
    have hHC1 : ‖H‖ ≤ ε / (2 * C₁) := (hH.trans_le (min_le_right _ _)).le
    have hSdiff := hih H hHδ₁
    have hSdiff1 : ‖closedLoopGramianTV A B (extendFinPolicies N (K + H)) S₀ t - S‖ ≤ 1 :=
      hSdiff.trans (min_le_left _ _)
    have hSdiff_eps :
        ‖closedLoopGramianTV A B (extendFinPolicies N (K + H)) S₀ t - S‖ ≤ ε / (2 * C₂) :=
      hSdiff.trans (min_le_right _ _)
    have hMdiff : ‖(A - B * extendFinPolicies N (K + H) t) - M₀‖ ≤ ‖B‖ * ‖H‖ := by
      have heq : (A - B * extendFinPolicies N (K + H) t) - M₀ =
          -(B * extendFinPolicies N H t) := by
        dsimp only [M₀]; rw [extendFinPolicies_add, Matrix.mul_add]; abel
      rw [heq, norm_neg]
      have hHle : ‖extendFinPolicies N H t‖ ≤ ‖H‖ := by
        by_cases ht : t < N
        · rw [extendFinPolicies_apply_lt H ht]; exact norm_le_pi_norm H ⟨t, ht⟩
        · simp [extendFinPolicies, ht, norm_nonneg]
      exact (Matrix.frobenius_norm_mul B _).trans
        (mul_le_mul_of_nonneg_left hHle (norm_nonneg _))
    let S' := closedLoopGramianTV A B (extendFinPolicies N (K + H)) S₀ t
    let M' := A - B * extendFinPolicies N (K + H) t
    let δM := M' - M₀
    have hid : M' * S' * M'ᵀ - M₀ * S * M₀ᵀ =
        δM * S' * M'ᵀ + M₀ * (S' - S) * M'ᵀ + M₀ * S * δMᵀ := by
      have hM' : M' = M₀ + δM := by dsimp [δM]; abel
      have hM'T : M'ᵀ = M₀ᵀ + δMᵀ := by rw [hM', Matrix.transpose_add]
      have h1 : M' * S' * M'ᵀ - M₀ * S * M₀ᵀ =
          δM * S' * M'ᵀ + (M₀ * S' * M'ᵀ - M₀ * S * M₀ᵀ) := by
        dsimp [δM]; simp only [Matrix.sub_mul]; abel
      have h2 : M₀ * S' * M'ᵀ - M₀ * S * M₀ᵀ = M₀ * (S' - S) * M'ᵀ + M₀ * S * δMᵀ := by
        rw [hM'T]
        simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [h1, h2, add_assoc]
    have hM'le : ‖M'‖ ≤ ‖M₀‖ + 1 := by
      calc ‖M'‖ = ‖M₀ + δM‖ := by rw [show M₀ + δM = M' by dsimp [δM]; abel]
        _ ≤ ‖M₀‖ + ‖δM‖ := norm_add_le _ _
        _ ≤ ‖M₀‖ + ‖B‖ * ‖H‖ := add_le_add le_rfl hMdiff
        _ ≤ ‖M₀‖ + 1 := add_le_add le_rfl hHB1
    have hS'le : ‖S'‖ ≤ ‖S‖ + 1 := by
      calc ‖S'‖ = ‖S + (S' - S)‖ := by rw [add_sub_cancel]
        _ ≤ ‖S‖ + ‖S' - S‖ := norm_add_le _ _
        _ ≤ ‖S‖ + 1 := add_le_add le_rfl hSdiff1
    have ht1 : ‖δM * S' * M'ᵀ‖ ≤ (‖S‖ + 1) * (‖M₀‖ + 1) * ‖B‖ * ‖H‖ := by
      calc ‖δM * S' * M'ᵀ‖ ≤ ‖δM * S'‖ * ‖M'ᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖δM‖ * ‖S'‖) * ‖M'‖ := by
            rw [frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ (‖B‖ * ‖H‖ * (‖S‖ + 1)) * (‖M₀‖ + 1) := by gcongr
        _ = (‖S‖ + 1) * (‖M₀‖ + 1) * ‖B‖ * ‖H‖ := by ring
    have ht2 : ‖M₀ * (S' - S) * M'ᵀ‖ ≤ ‖M₀‖ * (‖M₀‖ + 1) * ‖S' - S‖ := by
      calc ‖M₀ * (S' - S) * M'ᵀ‖ ≤ ‖M₀ * (S' - S)‖ * ‖M'ᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖M₀‖ * ‖S' - S‖) * ‖M'‖ := by
            rw [frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ (‖M₀‖ * ‖S' - S‖) * (‖M₀‖ + 1) := by gcongr
        _ = ‖M₀‖ * (‖M₀‖ + 1) * ‖S' - S‖ := by ring
    have ht3 : ‖M₀ * S * δMᵀ‖ ≤ ‖M₀‖ * ‖S‖ * ‖B‖ * ‖H‖ := by
      calc ‖M₀ * S * δMᵀ‖ ≤ ‖M₀ * S‖ * ‖δMᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖M₀‖ * ‖S‖) * ‖δM‖ := by
            rw [frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ (‖M₀‖ * ‖S‖) * (‖B‖ * ‖H‖) := by gcongr
        _ = ‖M₀‖ * ‖S‖ * ‖B‖ * ‖H‖ := by ring
    change ‖M' * S' * M'ᵀ - M₀ * S * M₀ᵀ‖ ≤ ε
    rw [hid]
    calc ‖δM * S' * M'ᵀ + M₀ * (S' - S) * M'ᵀ + M₀ * S * δMᵀ‖
        ≤ (‖δM * S' * M'ᵀ‖ + ‖M₀ * (S' - S) * M'ᵀ‖) + ‖M₀ * S * δMᵀ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((‖S‖ + 1) * (‖M₀‖ + 1) * ‖B‖ * ‖H‖ + ‖M₀‖ * (‖M₀‖ + 1) * ‖S' - S‖) +
            ‖M₀‖ * ‖S‖ * ‖B‖ * ‖H‖ :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ ≤ C₁ * ‖H‖ + C₂ * ‖S' - S‖ := by
          dsimp only [C₁, C₂]; have : 0 ≤ ‖H‖ := norm_nonneg _; have : 0 ≤ ‖S' - S‖ := norm_nonneg _
          linarith
      _ ≤ C₁ * (ε / (2 * C₁)) + C₂ * (ε / (2 * C₂)) := by gcongr
      _ = ε := by field_simp [hC₁.ne', hC₂.ne']; ring

/-- **Fréchet differentiability of finite-horizon LQR cost**: for symmetric `Q`, `R`, `QN`, `S₀`,
the map `K ↦ finiteLqrCost A B Q R QN S₀ N (extendFinPolicies N K)` on `Fin N → Matrix m n ℝ`
(equipped with the Frobenius norm on each stage matrix) is everywhere Fréchet differentiable
with gradient components `finiteLqrGrad A B Q R QN S₀ N (extendFinPolicies N K) t`. -/
theorem hasFDerivAt_finiteLqrCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm) (hS₀ : S₀.IsSymm)
    (N : ℕ) (K : Fin N → Matrix m n ℝ) :
    HasFDerivAt
      (fun K' : Fin N → Matrix m n ℝ ↦ finiteLqrCost A B Q R QN S₀ N (extendFinPolicies N K'))
      (LinearMap.mkContinuous
        ({ toFun := fun H : Fin N → Matrix m n ℝ ↦
            ∑ t : Fin N,
              ((finiteLqrGrad A B Q R QN S₀ N (extendFinPolicies N K) t.1)ᵀ * H t).trace
           map_add' := fun H₁ H₂ ↦ by
             simp only [Pi.add_apply, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
           map_smul' := fun c H ↦ by
             simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
               Finset.mul_sum, RingHom.id_apply] } : (Fin N → Matrix m n ℝ) →ₗ[ℝ] ℝ)
        (∑ t : Fin N, ‖finiteLqrGrad A B Q R QN S₀ N (extendFinPolicies N K) t.1‖)
        fun H ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          refine (norm_sum_le Finset.univ fun t : Fin N ↦
            ((finiteLqrGrad A B Q R QN S₀ N (extendFinPolicies N K) t.1)ᵀ *
              H t).trace).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          exact (trace_transpose_mul_norm_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm H t) (norm_nonneg _))) K := by
  classical
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  set K₀ := extendFinPolicies N K
  let P := finiteClosedLoopValue A B Q R QN N K₀
  let E : ℕ → Matrix m n ℝ := fun t ↦
    (R + Bᵀ * P (t + 1) * B) * K₀ t - Bᵀ * P (t + 1) * A
  let Hmat : ℕ → Matrix m m ℝ := fun t ↦ R + Bᵀ * P (t + 1) * B
  let S₀' : ℕ → Matrix n n ℝ := closedLoopGramianTV A B K₀ S₀
  let S' : ℕ → (Fin N → Matrix m n ℝ) → Matrix n n ℝ :=
    fun t H ↦ closedLoopGramianTV A B (extendFinPolicies N (K + H)) S₀ t
  have hterm : ∀ t : ℕ, ∀ᶠ H in 𝓝 (0 : Fin N → Matrix m n ℝ),
      2 * ‖E t‖ * ‖S' t H - S₀' t‖ + ‖Hmat t‖ * ‖S' t H‖ * ‖H‖ ≤ c / (N + 1 : ℝ) := by
    intro t
    let cap : ℝ := ‖Hmat t‖ * (‖S₀' t‖ + 1) + 1
    let denE : ℝ := 2 * ‖E t‖ + 1
    have hcap : 0 < cap := by positivity
    have hdenE : 0 < denE := by positivity
    obtain ⟨δt, hδt, hSdiff⟩ := closedLoopGramianTV_extend_eps A B S₀ N K t
      (min 1 (c / (2 * (N + 1 : ℝ) * denE))) (lt_min zero_lt_one (by positivity))
    let δ := min δt (c / (2 * (N + 1 : ℝ) * cap))
    have hδ : 0 < δ := lt_min hδt (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Fin N → Matrix m n ℝ) hδ] with H hH
    rw [Metric.mem_ball, dist_zero_right] at hH
    have hdiff := hSdiff H (hH.trans_le (min_le_left _ _))
    have hdiff1 : ‖S' t H - S₀' t‖ ≤ 1 := hdiff.trans (min_le_left _ _)
    have hdiff_c : ‖S' t H - S₀' t‖ ≤ c / (2 * (N + 1 : ℝ) * denE) :=
      hdiff.trans (min_le_right _ _)
    have hSnorm : ‖S' t H‖ ≤ ‖S₀' t‖ + 1 := by
      calc ‖S' t H‖ = ‖S₀' t + (S' t H - S₀' t)‖ := by rw [add_sub_cancel]
        _ ≤ ‖S₀' t‖ + ‖S' t H - S₀' t‖ := norm_add_le _ _
        _ ≤ ‖S₀' t‖ + 1 := add_le_add le_rfl hdiff1
    have hH_c : ‖H‖ ≤ c / (2 * (N + 1 : ℝ) * cap) := (hH.trans_le (min_le_right _ _)).le
    have ht1 : 2 * ‖E t‖ * ‖S' t H - S₀' t‖ ≤ c / (2 * (N + 1 : ℝ)) := by
      calc 2 * ‖E t‖ * ‖S' t H - S₀' t‖ ≤ denE * ‖S' t H - S₀' t‖ := by
            gcongr; dsimp [denE]; linarith
        _ ≤ denE * (c / (2 * (N + 1 : ℝ) * denE)) := mul_le_mul_of_nonneg_left hdiff_c hdenE.le
        _ = c / (2 * (N + 1 : ℝ)) := by field_simp [hdenE.ne']
    have ht2 : ‖Hmat t‖ * ‖S' t H‖ * ‖H‖ ≤ c / (2 * (N + 1 : ℝ)) := by
      calc ‖Hmat t‖ * ‖S' t H‖ * ‖H‖ ≤ cap * ‖H‖ := by
            gcongr; calc ‖Hmat t‖ * ‖S' t H‖ ≤ ‖Hmat t‖ * (‖S₀' t‖ + 1) := by gcongr
              _ ≤ cap := by dsimp [cap]; linarith
        _ ≤ cap * (c / (2 * (N + 1 : ℝ) * cap)) := mul_le_mul_of_nonneg_left hH_c hcap.le
        _ = c / (2 * (N + 1 : ℝ)) := by field_simp [hcap.ne']
    exact (add_le_add ht1 ht2).trans_eq (by field_simp; ring)
  filter_upwards [(Finset.eventually_all (Finset.range N)).mpr fun t _ ↦ hterm t] with H hH_all
  have hH_le : ∑ t ∈ Finset.range N,
      (2 * ‖E t‖ * ‖S' t H - S₀' t‖ + ‖Hmat t‖ * ‖S' t H‖ * ‖H‖) ≤ c := by
    calc ∑ t ∈ Finset.range N,
          (2 * ‖E t‖ * ‖S' t H - S₀' t‖ + ‖Hmat t‖ * ‖S' t H‖ * ‖H‖)
        ≤ ∑ _ ∈ Finset.range N, (c / (N + 1 : ℝ)) := Finset.sum_le_sum hH_all
      _ = (N : ℝ) * (c / (N + 1 : ℝ)) := by simp
      _ = ((N : ℝ) / (N + 1 : ℝ)) * c := by ring
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) hc.le
      _ = c := one_mul c
  have hlin_eq :
      ∑ t : Fin N, ((finiteLqrGrad A B Q R QN S₀ N K₀ t.1)ᵀ * H t).trace =
        ∑ t ∈ Finset.range N, 2 * ((extendFinPolicies N H t)ᵀ * E t * S₀' t).trace := by
    have hf : ∑ t : Fin N, ((finiteLqrGrad A B Q R QN S₀ N K₀ t.1)ᵀ * H t).trace =
        ∑ t ∈ Finset.range N,
          ((finiteLqrGrad A B Q R QN S₀ N K₀ t)ᵀ * extendFinPolicies N H t).trace := by
      rw [← Fin.sum_univ_eq_sum_range (fun t ↦
        ((finiteLqrGrad A B Q R QN S₀ N K₀ t)ᵀ * extendFinPolicies N H t).trace) N]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [extendFinPolicies_apply_lt H t.isLt]
    rw [hf]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [finiteLqrGrad_apply_lt A B Q R QN S₀ (Finset.mem_range.mp ht) K₀]
    change (((2 : ℝ) • (E t * S₀' t))ᵀ * extendFinPolicies N H t).trace =
      2 * ((extendFinPolicies N H t)ᵀ * E t * S₀' t).trace
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc ((E t * S₀' t)ᵀ * extendFinPolicies N H t).trace
        = (((E t * S₀' t)ᵀ * extendFinPolicies N H t)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((extendFinPolicies N H t)ᵀ * E t * S₀' t).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hcost_diff := finiteLqrCost_sub_eq_sum_trace A B hQ hR hQN hS₀ N K₀
    (extendFinPolicies N (K + H))
  have hKdiff : ∀ t, extendFinPolicies N (K + H) t - K₀ t = extendFinPolicies N H t := fun t ↦ by
    dsimp only [K₀]; rw [extendFinPolicies_add, add_sub_cancel_left]
  simp_rw [hKdiff] at hcost_diff
  change ‖(finiteLqrCost A B Q R QN S₀ N (extendFinPolicies N (K + H)) -
      finiteLqrCost A B Q R QN S₀ N K₀) -
      ∑ t : Fin N, ((finiteLqrGrad A B Q R QN S₀ N K₀ t.1)ᵀ * H t).trace‖ ≤ c * ‖H‖
  rw [hcost_diff, hlin_eq, ← Finset.sum_sub_distrib]
  have hsplit : ∀ t ∈ Finset.range N,
      (2 * ((extendFinPolicies N H t)ᵀ * E t * S' t H).trace +
        ((extendFinPolicies N H t)ᵀ * Hmat t * extendFinPolicies N H t * S' t H).trace) -
        2 * ((extendFinPolicies N H t)ᵀ * E t * S₀' t).trace =
      2 * ((extendFinPolicies N H t)ᵀ * (E t * (S' t H - S₀' t))).trace +
        ((extendFinPolicies N H t)ᵀ * (Hmat t * extendFinPolicies N H t * S' t H)).trace :=
    fun t _ ↦ by simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]; ring
  rw [Finset.sum_congr rfl hsplit]
  refine (norm_sum_le (Finset.range N) _).trans ?_
  calc ∑ t ∈ Finset.range N,
        ‖2 * ((extendFinPolicies N H t)ᵀ * (E t * (S' t H - S₀' t))).trace +
          ((extendFinPolicies N H t)ᵀ * (Hmat t * extendFinPolicies N H t * S' t H)).trace‖
      ≤ ∑ t ∈ Finset.range N,
          (2 * ‖E t‖ * ‖S' t H - S₀' t‖ + ‖Hmat t‖ * ‖S' t H‖ * ‖H‖) * ‖H‖ := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hH_t : ‖extendFinPolicies N H t‖ ≤ ‖H‖ := by
          rw [extendFinPolicies_apply_lt H (Finset.mem_range.mp ht)]
          exact norm_le_pi_norm H ⟨t, Finset.mem_range.mp ht⟩
        have ht1 : ‖2 * ((extendFinPolicies N H t)ᵀ * (E t * (S' t H - S₀' t))).trace‖ ≤
            (2 * ‖E t‖ * ‖S' t H - S₀' t‖) * ‖H‖ := by
          rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
          calc 2 * ‖((extendFinPolicies N H t)ᵀ * (E t * (S' t H - S₀' t))).trace‖
              ≤ 2 * (‖extendFinPolicies N H t‖ * ‖E t * (S' t H - S₀' t)‖) :=
                mul_le_mul_of_nonneg_left (trace_transpose_mul_norm_le _ _) (by norm_num)
            _ ≤ 2 * (‖H‖ * (‖E t‖ * ‖S' t H - S₀' t‖)) := by
                gcongr; exact Matrix.frobenius_norm_mul _ _
            _ = (2 * ‖E t‖ * ‖S' t H - S₀' t‖) * ‖H‖ := by ring
        have ht2 :
            ‖((extendFinPolicies N H t)ᵀ * (Hmat t * extendFinPolicies N H t * S' t H)).trace‖ ≤
              (‖Hmat t‖ * ‖S' t H‖ * ‖H‖) * ‖H‖ := by
          calc ‖((extendFinPolicies N H t)ᵀ * (Hmat t * extendFinPolicies N H t * S' t H)).trace‖
              ≤ ‖extendFinPolicies N H t‖ * ‖Hmat t * extendFinPolicies N H t * S' t H‖ :=
                trace_transpose_mul_norm_le _ _
            _ ≤ ‖H‖ * ((‖Hmat t‖ * ‖extendFinPolicies N H t‖) * ‖S' t H‖) := by
                gcongr; exact (Matrix.frobenius_norm_mul _ _).trans
                  (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            _ ≤ ‖H‖ * ((‖Hmat t‖ * ‖H‖) * ‖S' t H‖) := by gcongr
            _ = (‖Hmat t‖ * ‖S' t H‖ * ‖H‖) * ‖H‖ := by ring
        exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
    _ = (∑ t ∈ Finset.range N, (2 * ‖E t‖ * ‖S' t H - S₀' t‖ + ‖Hmat t‖ * ‖S' t H‖ * ‖H‖)) *
          ‖H‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hH_le (norm_nonneg _)

private lemma eigenvalues₀_last_pos_fh {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hW.eigenvalues_pos _

private lemma eigenvalues₀_last_smul_one_le_fh {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    (W - hW.isHermitian.eigenvalues₀
        ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • 1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hW.isHermitian.sub (isHermitian_smul_one _), fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  have hr := hW.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (WithLp.toLp 2 x)
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hinner : ⟪WithLp.toLp 2 x, W.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (W *ᵥ x) := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.inner_toEuclideanCLM W (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  rw [hnorm, hinner] at hr; simpa only [star_trivial] using hr

private lemma smul_one_sub_posSemidef_fh {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosSemidef) :
    (hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • 1 - W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_one _).sub hW.isHermitian, fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  have hr := hW.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (WithLp.toLp 2 x)
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hinner : ⟪WithLp.toLp 2 x, W.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (W *ᵥ x) := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.inner_toEuclideanCLM W (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  rw [hnorm, hinner] at hr; simpa only [star_trivial] using hr

private lemma inv_smul_one_sub_inv_posSemidef_fh [DecidableEq m] [Nonempty m] {S R : Matrix m m ℝ}
    (hS : S.PosDef) (hR : R.PosDef) (hSR : (S - R).PosSemidef) :
    ((hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ • 1 - S⁻¹).PosSemidef := by
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hrmin : 0 < rmin := eigenvalues₀_last_pos_fh hR
  set C := CFC.sqrt S
  have hC := hS.posDef_cfcSqrt.1
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq
  have hCinv_symm : (C⁻¹)ᵀ = C⁻¹ := hC.inv.isHermitian.isSymm.eq
  have hC_sq : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hCinv_sq : C⁻¹ * C⁻¹ = S⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hCinvC : C⁻¹ * C = 1 :=
      Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
    rw [← hC_sq, Matrix.mul_assoc C⁻¹ C⁻¹ (C * C), ← Matrix.mul_assoc C⁻¹ C C, hCinvC,
      Matrix.one_mul, hCinvC]
  have hSr : (S - rmin • 1).PosSemidef := by
    rw [show S - rmin • 1 = (S - R) + (R - rmin • 1) by abel]
    exact hSR.add (eigenvalues₀_last_smul_one_le_fh hR)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_one _).sub hS.inv.isHermitian, fun u ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  simp only [star_trivial]
  set w := C⁻¹ *ᵥ u
  have hu : C *ᵥ w = u := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), Matrix.one_mulVec]
  have hLHS : u ⬝ᵥ (S⁻¹ *ᵥ u) = w ⬝ᵥ w := by
    calc u ⬝ᵥ (S⁻¹ *ᵥ u) = u ⬝ᵥ (C⁻¹ *ᵥ w) := by rw [← hCinv_sq, Matrix.mulVec_mulVec]
      _ = (C⁻¹ᵀ *ᵥ u) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = w ⬝ᵥ w := by rw [hCinv_symm]
  have hRHS : u ⬝ᵥ u = w ⬝ᵥ (S *ᵥ w) := by
    calc u ⬝ᵥ u = (C *ᵥ w) ⬝ᵥ (C *ᵥ w) := by rw [hu]
      _ = (Cᵀ *ᵥ w) ⬝ᵥ (C *ᵥ w) := by rw [hCsymm]
      _ = w ⬝ᵥ (C *ᵥ (C *ᵥ w)) := by
          rw [Matrix.mulVec_transpose]; exact (Matrix.dotProduct_mulVec w C _).symm
      _ = w ⬝ᵥ (S *ᵥ w) := by rw [Matrix.mulVec_mulVec, hC_sq]
  have hquad : rmin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w) := by
    have hq := hSr.dotProduct_mulVec_nonneg w
    rwa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  rw [hLHS, hRHS]
  exact (le_inv_mul_iff₀ hrmin).mpr (mul_comm rmin _ ▸ hquad)

private lemma sq_sub_smul_one_posSemidef_fh [DecidableEq n] [Nonempty n] {SigmaK : Matrix n n ℝ}
    (hSigmaK : SigmaK.PosDef) :
    (SigmaK * SigmaK - (hSigmaK.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2 • 1).PosSemidef := by
  set smin := hSigmaK.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsmin : 0 < smin := eigenvalues₀_last_pos_fh hSigmaK
  have hSigmasymm : SigmaKᵀ = SigmaK := hSigmaK.isHermitian.isSymm.eq
  have hSigmasq_psd : (SigmaK * SigmaK).PosSemidef := by
    nth_rewrite 1 [← hSigmasymm]
    simpa only [Matrix.mul_one] using posSemidef_transpose_mul_mul SigmaK
      (Matrix.PosDef.one.posSemidef : (1 : Matrix n n ℝ).PosSemidef)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hSigmasq_psd.isHermitian.sub (isHermitian_smul_one _), fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  simp only [star_trivial]
  have h1 : smin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (SigmaK *ᵥ x) := by
    have hq := (eigenvalues₀_last_smul_one_le_fh hSigmaK).dotProduct_mulVec_nonneg x
    rwa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  have hcs : x ⬝ᵥ (SigmaK *ᵥ x) ≤ √(x ⬝ᵥ x) * √((SigmaK *ᵥ x) ⬝ᵥ (SigmaK *ᵥ x)) := by
    have h2 := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 (SigmaK *ᵥ x))
    have hnx : ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
      simpa [dotProduct, sq] using EuclideanSpace.norm_eq (WithLp.toLp 2 x)
    have hnSx : ‖WithLp.toLp 2 (SigmaK *ᵥ x)‖ = √((SigmaK *ᵥ x) ⬝ᵥ (SigmaK *ᵥ x)) := by
      simpa [dotProduct, sq] using EuclideanSpace.norm_eq (WithLp.toLp 2 (SigmaK *ᵥ x))
    have hin : ⟪WithLp.toLp 2 x, WithLp.toLp 2 (SigmaK *ᵥ x)⟫_ℝ = x ⬝ᵥ (SigmaK *ᵥ x) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hnx, hnSx, hin] at h2; exact (le_abs_self _).trans h2
  have hSsq : (SigmaK *ᵥ x) ⬝ᵥ (SigmaK *ᵥ x) = x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x) := by
    nth_rewrite 1 [← hSigmasymm]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hSsq] at hcs
  have hx0 : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg' x
  have hSx0 : 0 ≤ x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x) := by
    simpa only [star_trivial] using hSigmasq_psd.dotProduct_mulVec_nonneg x
  have hsq : (smin * (x ⬝ᵥ x)) ^ 2 ≤ (√(x ⬝ᵥ x) * √(x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hsmin.le hx0) (h1.trans hcs) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hSx0] at hsq
  by_cases hxx : x ⬝ᵥ x = 0
  · rw [hxx, mul_zero]; exact hSx0
  · have hxx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hx0 (Ne.symm hxx)
    exact le_of_mul_le_mul_right (by linarith :
      smin ^ 2 * (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤ (x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x)) * (x ⬝ᵥ x)) hxx_pos

/-- **Unconditional finite-horizon LQR excess domination** (`formulation.tex`, line 45): for any
`Q.PosSemidef`, `R.PosDef`, `QN.PosSemidef`, `S₀.PosSemidef`, and arbitrary policy `K` (requiring
no stability condition),
`J(K) - J(K*) ≤ ∑ t < N, (λ_max(S_t^*) / λ_min(R)) ‖E_t(K)‖_F²`. -/
theorem finiteLqrCost_sub_opt_le_sum_sq_excess [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ N K -
        finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) ≤
      ∑ t ∈ Finset.range N,
        ((posSemidef_closedLoopGramianTV A B (finiteOptGain A B Q R QN N)
              hS₀ t).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          hR.isHermitian.eigenvalues₀
            ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
          ‖(R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * B) * K t -
            Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * A‖ ^ 2 := by
  let Kstar := finiteOptGain A B Q R QN N
  let P := finiteClosedLoopValue A B Q R QN N K
  let Sigmastar := closedLoopGramianTV A B Kstar S₀
  let E : ℕ → Matrix m n ℝ := fun t ↦ (R + Bᵀ * P (t + 1) * B) * K t - Bᵀ * P (t + 1) * A
  let H : ℕ → Matrix m m ℝ := fun t ↦ R + Bᵀ * P (t + 1) * B
  have hP_psd : ∀ t, (P t).PosSemidef := fun t ↦
    posSemidef_finiteClosedLoopValue A B hQ hR.posSemidef hQN N K t
  have hH_pos : ∀ t, (H t).PosDef := fun t ↦
    hR.add_posSemidef (posSemidef_transpose_mul_mul B (hP_psd (t + 1)))
  have hSigmastar_psd : ∀ t, (Sigmastar t).PosSemidef := fun t ↦
    posSemidef_closedLoopGramianTV A B Kstar hS₀ t
  have hdiff := finiteLqrCost_sub_eq_sum_trace A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
    hQN.isHermitian.isSymm hS₀.isHermitian.isSymm N K Kstar
  have hterm_le : ∀ t ∈ Finset.range N,
      -(2 * ((Kstar t - K t)ᵀ * E t * Sigmastar t).trace +
          ((Kstar t - K t)ᵀ * H t * (Kstar t - K t) * Sigmastar t).trace) ≤
        ((E t)ᵀ * (H t)⁻¹ * E t * Sigmastar t).trace := fun t _ ↦ by
    set Δ := Kstar t - K t
    set U := Δ + (H t)⁻¹ * E t
    have hHinv_symm : ((H t)⁻¹)ᵀ = (H t)⁻¹ := (hH_pos t).inv.isHermitian.isSymm.eq
    have hSigmastar_symm : (Sigmastar t)ᵀ = Sigmastar t :=
      (hSigmastar_psd t).isHermitian.isSymm.eq
    have hHinvH : (H t)⁻¹ * H t = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hH_pos t).isUnit)
    have hHHinv : H t * (H t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hH_pos t).isUnit)
    have hcomp : Uᵀ * H t * U = Δᵀ * H t * Δ + Δᵀ * E t + (E t)ᵀ * Δ +
        (E t)ᵀ * (H t)⁻¹ * E t := by
      dsimp only [U]
      rw [Matrix.transpose_add, Matrix.transpose_mul, hHinv_symm]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (H t)⁻¹ (H t) Δ, hHinvH, Matrix.one_mul,
        ← Matrix.mul_assoc (H t) (H t)⁻¹ (E t), hHHinv, Matrix.one_mul]
      abel
    have hU_nn : 0 ≤ ((Uᵀ * H t * U) * Sigmastar t).trace :=
      trace_mul_nonneg_of_posSemidef (posSemidef_transpose_mul_mul U (hH_pos t).posSemidef)
        (hSigmastar_psd t)
    have hEtr : ((E t)ᵀ * Δ * Sigmastar t).trace = (Δᵀ * E t * Sigmastar t).trace := by
      calc ((E t)ᵀ * Δ * Sigmastar t).trace
          = (((E t)ᵀ * Δ * Sigmastar t)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (Sigmastar t * (Δᵀ * E t)).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc, hSigmastar_symm,
              Matrix.transpose_transpose]
        _ = (Δᵀ * E t * Sigmastar t).trace := Matrix.trace_mul_comm (Sigmastar t) (Δᵀ * E t)
    rw [hcomp] at hU_nn
    simp only [Matrix.add_mul, Matrix.trace_add] at hU_nn
    rw [hEtr] at hU_nn
    simp only [Matrix.mul_assoc] at hU_nn ⊢
    linarith
  have hJ_le : finiteLqrCost A B Q R QN S₀ N K - finiteLqrCost A B Q R QN S₀ N Kstar ≤
      ∑ t ∈ Finset.range N, (((E t)ᵀ * (H t)⁻¹ * E t) * Sigmastar t).trace := by
    rw [← neg_sub (finiteLqrCost A B Q R QN S₀ N Kstar), hdiff, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t ht ↦ hterm_le t ht
  refine hJ_le.trans (Finset.sum_le_sum fun t _ ↦ ?_)
  set σmax := (hSigmastar_psd t).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hσ_nn : 0 ≤ σmax := (hSigmastar_psd t).eigenvalues₀_nonneg _
  have hstep1 : (((E t)ᵀ * (H t)⁻¹ * E t) * Sigmastar t).trace ≤
      σmax * ((E t)ᵀ * (H t)⁻¹ * E t).trace := by
    have hpos := trace_mul_nonneg_of_posSemidef
      (posSemidef_transpose_mul_mul (E t) (hH_pos t).inv.posSemidef)
      (smul_one_sub_posSemidef_fh (hSigmastar_psd t))
    rwa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at hpos
  have hstep2 : ((E t)ᵀ * (H t)⁻¹ * E t).trace ≤ rmin⁻¹ * ((E t)ᵀ * E t).trace := by
    have hHR : (H t - R).PosSemidef := by
      rw [show H t - R = Bᵀ * P (t + 1) * B by dsimp [H]; abel]
      exact posSemidef_transpose_mul_mul B (hP_psd (t + 1))
    have htr := (posSemidef_transpose_mul_mul (E t)
      (inv_smul_one_sub_inv_posSemidef_fh (hH_pos t) hR hHR)).trace_nonneg
    have hmat : (E t)ᵀ * (rmin⁻¹ • (1 : Matrix m m ℝ) - (H t)⁻¹) =
        rmin⁻¹ • (E t)ᵀ - (E t)ᵀ * (H t)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rwa [hmat, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      sub_nonneg] at htr
  have hnorm : ((E t)ᵀ * E t).trace = ‖E t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  calc (((E t)ᵀ * (H t)⁻¹ * E t) * Sigmastar t).trace
      ≤ σmax * ((E t)ᵀ * (H t)⁻¹ * E t).trace := hstep1
    _ ≤ σmax * (rmin⁻¹ * ((E t)ᵀ * E t).trace) := mul_le_mul_of_nonneg_left hstep2 hσ_nn
    _ = (σmax / rmin) * ‖E t‖ ^ 2 := by rw [hnorm, div_eq_mul_inv]; ring

/-- **Finite-horizon LQR gradient domination (Polyak–Łojasiewicz inequality)**
(`formulation.tex`, line 45): when `Q.PosSemidef`, `R.PosDef`, `QN.PosSemidef`, `S₀.PosSemidef`,
and all closed-loop stage covariances `S_t^K` for $t < N$ are positive definite (requiring no
stability condition),
`J(K) - J(K*) ≤ ∑ t : Fin N, (λ_max(S_t^*) / (4 λ_min(R) λ_min(S_t^K)²)) ‖∇_{K_t} J(K)‖_F²`. -/
theorem finiteLqrCost_sub_opt_le_sum_sq_norm_grad [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ)
    (hGram : ∀ t, t < N → (closedLoopGramianTV A B K S₀ t).PosDef) :
    finiteLqrCost A B Q R QN S₀ N K -
        finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) ≤
      ∑ t : Fin N,
        ((posSemidef_closedLoopGramianTV A B (finiteOptGain A B Q R QN N)
              hS₀ t.1).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (4 *
            hR.isHermitian.eigenvalues₀
              ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
            ((hGram t.1 t.isLt).isHermitian.eigenvalues₀
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2)) *
          ‖finiteLqrGrad A B Q R QN S₀ N K t.1‖ ^ 2 := by
  refine (finiteLqrCost_sub_opt_le_sum_sq_excess A B hQ hR hQN hS₀ N K).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
    ((posSemidef_closedLoopGramianTV A B (finiteOptGain A B Q R QN N)
          hS₀ t).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
      hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      ‖(R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * B) * K t -
        Bᵀ * finiteClosedLoopValue A B Q R QN N K (t + 1) * A‖ ^ 2) N]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have htN : t.1 < N := t.isLt
  set SigmaK := closedLoopGramianTV A B K S₀ t.1
  set hSigmaK := hGram t.1 htN
  set E := (R + Bᵀ * finiteClosedLoopValue A B Q R QN N K (t.1 + 1) * B) * K t.1 -
    Bᵀ * finiteClosedLoopValue A B Q R QN N K (t.1 + 1) * A
  set σmax := (posSemidef_closedLoopGramianTV A B (finiteOptGain A B Q R QN N) hS₀
    t.1).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set smin := hSigmaK.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hrmin : 0 < rmin := eigenvalues₀_last_pos_fh hR
  have hsmin : 0 < smin := eigenvalues₀_last_pos_fh hSigmaK
  have hσ_nn : 0 ≤ σmax :=
    (posSemidef_closedLoopGramianTV A B (finiteOptGain A B Q R QN N) hS₀ t.1).eigenvalues₀_nonneg _
  have hSigmasymm : SigmaKᵀ = SigmaK := hSigmaK.isHermitian.isSymm.eq
  have hpos := trace_mul_nonneg_of_posSemidef
    (posSemidef_transpose_mul_mul E (Matrix.PosDef.one.posSemidef : (1 : Matrix m m ℝ).PosSemidef))
    (sq_sub_smul_one_posSemidef_fh hSigmaK)
  have htr_eq : ((Eᵀ * (1 : Matrix m m ℝ) * E) *
      (SigmaK * SigmaK - smin ^ 2 • (1 : Matrix n n ℝ))).trace =
      ((E * SigmaK)ᵀ * (E * SigmaK)).trace - smin ^ 2 * (Eᵀ * E).trace := by
    rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc ((Eᵀ * E) * (SigmaK * SigmaK)).trace
        = (Eᵀ * E * SigmaK * SigmaK).trace := by simp only [Matrix.mul_assoc]
      _ = (SigmaK * (Eᵀ * E * SigmaK)).trace := Matrix.trace_mul_comm _ SigmaK
      _ = ((SigmaK * Eᵀ) * (E * SigmaK)).trace := by simp only [Matrix.mul_assoc]
      _ = ((E * SigmaK)ᵀ * (E * SigmaK)).trace := by rw [Matrix.transpose_mul, hSigmasymm]
  have hnorm_E : (Eᵀ * E).trace = ‖E‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnorm_ES : ((E * SigmaK)ᵀ * (E * SigmaK)).trace = ‖E * SigmaK‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsmin_sq_le : smin ^ 2 * ‖E‖ ^ 2 ≤ ‖E * SigmaK‖ ^ 2 := by
    rw [htr_eq, hnorm_E, hnorm_ES, sub_nonneg] at hpos; exact hpos
  have hgrad_norm : ‖finiteLqrGrad A B Q R QN S₀ N K t.1‖ ^ 2 = 4 * ‖E * SigmaK‖ ^ 2 := by
    rw [finiteLqrGrad_apply_lt A B Q R QN S₀ htN K]
    change ‖(2 : ℝ) • (E * SigmaK)‖ ^ 2 = 4 * ‖E * SigmaK‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  have hE_le : ‖E‖ ^ 2 ≤ (1 / (4 * smin ^ 2)) * ‖finiteLqrGrad A B Q R QN S₀ N K t.1‖ ^ 2 := by
    rw [hgrad_norm]
    have hs2 : 0 < smin ^ 2 := sq_pos_of_pos hsmin
    calc ‖E‖ ^ 2 = (smin ^ 2)⁻¹ * (smin ^ 2 * ‖E‖ ^ 2) := by field_simp [hs2.ne']
      _ ≤ (smin ^ 2)⁻¹ * ‖E * SigmaK‖ ^ 2 := mul_le_mul_of_nonneg_left hsmin_sq_le (by positivity)
      _ = (1 / (4 * smin ^ 2)) * (4 * ‖E * SigmaK‖ ^ 2) := by field_simp [hs2.ne']
  calc (σmax / rmin) * ‖E‖ ^ 2
      ≤ (σmax / rmin) * ((1 / (4 * smin ^ 2)) * ‖finiteLqrGrad A B Q R QN S₀ N K t.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hE_le (div_nonneg hσ_nn hrmin.le)
    _ = (σmax / (4 * rmin * smin ^ 2)) * ‖finiteLqrGrad A B Q R QN S₀ N K t.1‖ ^ 2 := by ring

/-- Positive definiteness of all closed-loop covariances `closedLoopGramianTV A B K S₀ t`
for $t \le N$ whenever `S₀.PosDef` and each `A - B * K t` ($t < N$) is invertible (without any
Schur stability requirement). -/
theorem posDef_closedLoopGramianTV_of_isUnit [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosDef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (hUnit : ∀ t < N, IsUnit (A - B * K t)) :
    ∀ t ≤ N, (closedLoopGramianTV A B K S₀ t).PosDef := fun t htN ↦ by
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    have ht : t < N := Nat.lt_of_succ_le htN
    have ih' := ih (Nat.le_of_lt ht)
    rw [closedLoopGramianTV_succ]
    let Φ := A - B * K t
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr
        (by simpa only [Matrix.transpose_transpose] using
          isSymm_transpose_mul_mul Φᵀ ih'.isHermitian.isSymm))
      fun x hx ↦ ?_
    have hΦt_det : IsUnit Φᵀ.det := by
      rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hUnit t ht
    have hx_ne : Φᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((Φᵀ)⁻¹ * Φᵀ) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hΦt_det]
        _ = (Φᵀ)⁻¹ *ᵥ (Φᵀ *ᵥ x) := (Matrix.mulVec_mulVec x (Φᵀ)⁻¹ Φᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hquad : x ⬝ᵥ ((Φ * closedLoopGramianTV A B K S₀ t * Φᵀ) *ᵥ x) =
        (Φᵀ *ᵥ x) ⬝ᵥ (closedLoopGramianTV A B K S₀ t *ᵥ (Φᵀ *ᵥ x)) := by
      rw [Matrix.mul_assoc Φ _ Φᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x Φ, Matrix.mulVec_transpose]
    simpa only [star_trivial, Φ, hquad] using ih'.dotProduct_mulVec_pos hx_ne

/-- Corollary of `finiteLqrCost_sub_opt_le_sum_sq_norm_grad` when `S₀.PosDef` and each
closed-loop matrix `A - B * K t` ($t < N$) is invertible (`IsUnit`), without Schur stability. -/
theorem finiteLqrCost_sub_opt_le_sum_sq_norm_grad_of_isUnit [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosDef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (hUnit : ∀ t < N, IsUnit (A - B * K t)) :
    finiteLqrCost A B Q R QN S₀ N K -
        finiteLqrCost A B Q R QN S₀ N (finiteOptGain A B Q R QN N) ≤
      ∑ t : Fin N,
        ((posSemidef_closedLoopGramianTV A B (finiteOptGain A B Q R QN N)
              hS₀.posSemidef t.1).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (4 *
            hR.isHermitian.eigenvalues₀
              ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
            ((posDef_closedLoopGramianTV_of_isUnit A B hS₀ N K hUnit t.1
                t.isLt.le).isHermitian.eigenvalues₀
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2)) *
          ‖finiteLqrGrad A B Q R QN S₀ N K t.1‖ ^ 2 :=
  finiteLqrCost_sub_opt_le_sum_sq_norm_grad A B hQ hR hQN hS₀.posSemidef N K fun t ht ↦
    posDef_closedLoopGramianTV_of_isUnit A B hS₀ N K hUnit t ht.le

/-- **First-order stationarity implies global optimality for finite-horizon LQR**: when all stage
covariances `S_t^K` ($t < N$) are positive definite, `finiteLqrGrad A B Q R QN S₀ N K t = 0`
for all $t < N$ if and only if `K t = finiteOptGain A B Q R QN N t` for all $t < N$. -/
theorem finiteLqrGrad_eq_zero_iff_of_posDef [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosSemidef)
    (N : ℕ) (K : ℕ → Matrix m n ℝ)
    (hGram : ∀ t < N, (closedLoopGramianTV A B K S₀ t).PosDef) :
    (∀ t < N, finiteLqrGrad A B Q R QN S₀ N K t = 0) ↔
      ∀ t < N, K t = finiteOptGain A B Q R QN N t := by
  classical
  refine ⟨fun hgrad t ht ↦ ?_, fun heq t ht ↦ ?_⟩
  · have hpl := finiteLqrCost_sub_opt_le_sum_sq_norm_grad A B hQ hR hQN hS₀ N K hGram
    have hsum0 : (∑ s : Fin N,
        ((posSemidef_closedLoopGramianTV A B (finiteOptGain A B Q R QN N)
              hS₀ s.1).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (4 *
            hR.isHermitian.eigenvalues₀
              ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
            ((hGram s.1 s.isLt).isHermitian.eigenvalues₀
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2)) *
          ‖finiteLqrGrad A B Q R QN S₀ N K s.1‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [hgrad s.1 s.isLt, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [hsum0, sub_nonpos] at hpl
    have hopt := le_antisymm hpl (finiteLqrCost_opt_le A B hQ hR hQN hS₀ N K)
    have hmul := (finiteLqrCost_eq_opt_iff A B hQ hR hQN hS₀ N K).mp hopt t ht
    set Gram := closedLoopGramianTV A B K S₀ t
    have hGram_det := (Matrix.isUnit_iff_isUnit_det _).mp (hGram t ht).isUnit
    calc K t = (K t * Gram) * Gram⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGram_det, Matrix.mul_one]
      _ = (finiteOptGain A B Q R QN N t * Gram) * Gram⁻¹ := by rw [hmul]
      _ = finiteOptGain A B Q R QN N t := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGram_det, Matrix.mul_one]
  · have hval : ∀ d s, N - s = d →
        finiteClosedLoopValue A B Q R QN N K s = rdeMatrix A B Q R QN N s := by
      intro d; induction d with
      | zero =>
        intro s hs; have hle := Nat.sub_eq_zero_iff_le.mp hs
        rw [finiteClosedLoopValue_of_le A B Q R QN hle, rdeMatrix_of_le A B Q R QN hle]
      | succ d ih =>
        intro s hs; have hsN : s < N := by omega
        have hsub := Matrix.lyapunovStep_sub_riccatiStep A B hQ hR
          (posSemidef_rdeMatrix A B hQ hR hQN N (s + 1))
          (Matrix.lqrGain A B R (rdeMatrix A B Q R QN N (s + 1)))
        rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_eq_zero] at hsub
        rw [finiteClosedLoopValue_step A B Q R QN hsN, ih (s + 1) (by omega), heq s hsN,
          finiteOptGain_apply, hsub, rdeMatrix_step A B Q R QN hsN]
    rw [finiteLqrGrad_apply_lt A B Q R QN S₀ ht K, hval (N - (t + 1)) (t + 1) rfl, heq t ht,
      finiteOptGain_apply]
    have hmul := Matrix.lqrControlHessian_mul_lqrGain A B
      (Matrix.isUnit_lqrControlHessian B hR (posSemidef_rdeMatrix A B hQ hR hQN N (t + 1)))
    rw [Matrix.lqrControlHessian_def] at hmul
    rw [hmul, sub_self, Matrix.zero_mul, smul_zero]

end FrobeniusLandscape

/-- **Nonconvexity of the finite-horizon LQR objective (`formulation.tex`, line 45)**: on
`Fin 1` with `N = 2` and `(A, B, Q, R, QN, S₀) = (0, 1, 1, 1, 1, 1)` (satisfying `Q.PosDef`,
`R.PosDef`, `QN.PosDef`, `S₀.PosDef`), `finiteLqrCost` as a function on `Fin 2 → Matrix (Fin 1)
(Fin 1) ℝ` is not convex (`J(K₁) = 1`, `J(K₂) = 3`, yet `J((K₁ + K₂) / 2) = 14 > 2`). -/
theorem exists_not_convexOn_finiteLqrCost_fin_two :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    Q.PosDef ∧ R.PosDef ∧ QN.PosDef ∧ S₀.PosDef ∧
      ¬ ConvexOn ℝ Set.univ (fun K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ ↦
        finiteLqrCost A B Q R QN S₀ 2 (extendFinPolicies 2 K)) := by
  intro A B Q R QN S₀
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, fun hc ↦ ?_⟩
  let K₁ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, (10 : ℝ) • 1]
  let K₂ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, 0]
  have hle := hc.2 (Set.mem_univ K₁) (Set.mem_univ K₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hS0 : ∀ K : ℕ → Matrix (Fin 1) (Fin 1) ℝ, closedLoopGramianTV A B K S₀ 0 = 1 :=
    fun _ ↦ rfl
  have hS1 : ∀ K : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
      closedLoopGramianTV A B K S₀ 1 = ((K 0) 0 0 ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro K; ext i j; fin_cases i; fin_cases j
    simp [closedLoopGramianTV_succ, A, B, S₀, Matrix.mul_apply, sq]
  have hS2 : ∀ K : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
      closedLoopGramianTV A B K S₀ 2 =
        ((K 0) 0 0 ^ 2 * (K 1) 0 0 ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro K; rw [closedLoopGramianTV_succ, hS1 K]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Matrix.mul_apply]; ring
  have hval : ∀ K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ,
      finiteLqrCost A B Q R QN S₀ 2 (extendFinPolicies 2 K) =
        1 + 2 * (K 0) 0 0 ^ 2 + 2 * (K 0) 0 0 ^ 2 * (K 1) 0 0 ^ 2 := fun K ↦ by
    rw [finiteLqrCost_def, Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1, hS2]
    rw [extendFinPolicies_apply_lt K (by omega : 0 < 2),
      extendFinPolicies_apply_lt K (by omega : 1 < 2)]
    simp [Q, R, QN, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    ring
  have h1 : finiteLqrCost A B Q R QN S₀ 2 (extendFinPolicies 2 K₁) = 1 := by
    rw [hval]; simp [K₁]
  have h2 : finiteLqrCost A B Q R QN S₀ 2 (extendFinPolicies 2 K₂) = 3 := by
    rw [hval]; simp [K₂]; norm_num
  have hmid :
      finiteLqrCost A B Q R QN S₀ 2 (extendFinPolicies 2 ((1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₂)) =
        14 := by
    rw [hval]; simp [K₁, K₂]; norm_num
  dsimp only at hle
  rw [smul_eq_mul, smul_eq_mul, h1, h2, hmid] at hle
  norm_num at hle

end Papers.arxiv_2302_13144
