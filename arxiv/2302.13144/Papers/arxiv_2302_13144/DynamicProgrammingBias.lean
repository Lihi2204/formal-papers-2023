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
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.FiniteHorizonFormulation
public import Papers.arxiv_2302_13144.FiniteHorizonApprox

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Control.Riccati.FiniteHorizon
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Backward Dynamic Programming Error Propagation and Counterexamples

Formalization of Section 3.2, Remark 3.3, Appendix B, and Section 4 of Xiangyuan Zhang and Tamer
Başar, *"Revisiting LQR Control from the Perspective of Receding-Horizon Policy Gradient"*
(`arXiv:2302.13144`):
1. **Backward DP recursions & stage subproblem (`algorithm.tex` §3.2, `appendix.tex` App. B)**:
   `rhpgLyapBack`, `rhpgLyap` ($\tilde{P}_t$), `rhpgOptGain` ($\tilde{K}_t^*$), `rhpgRiccatiTarget`
   ($\tilde{P}_t^*$), `rhpgPolicyError` ($\delta_t$), `rhpgLyap_eq_rdeMatrix_of_eq`,
   `rhpgStagePolicy`, `rhpgStageCost`, `rhpgStageCost_eq_trace_lyapunovStep`,
   `rhpgStageCost_eq_completion_of_squares`, `rhpgStageCost_opt_le`, `rhpgStageCost_eq_opt_iff`.
2. **Appendix B exact identities & Theorem 3.2**: `rhpgLyap_sub_rhpgRiccatiTarget` (Eq. `(B.15)`),
   `rdeMatrix_sub_rhpgRiccatiTarget_woodbury` (Eq. `(B.13)`), `rhpgLyap_sub_dare_bounds`,
   `rhpgNormError`, `rhpgHorizon`, `rhpgErrorTol`, `rhpgErrorTol_pos`, `theorem_LQR_DP`,
   `theorem_LQR_DP_stabilizing`.
3. **Errata counterexamples & Section 4 benchmark**:
   `erratum_theorem_3_2_stability_margin_counterexample` (`algorithm.tex` Thm. 3.2),
   `erratum_appendix_b_p_contraction_counterexample` (`appendix.tex` Eq. `(B.16)`), and
   `sim_scalar_lqr_dare_witness` (`sim.tex` §4). (Finite- and infinite-horizon stochastic LQR
   theorems from `discussion.tex` §5.2 live in
   `Papers.arxiv_2302_13144.TradeoffsAndStochasticLqr`.)
-/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2302_13144

section PrivateHelpers
private lemma eigenvalues₀_last_pos' {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hW.eigenvalues_pos _
private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]
private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M
private lemma trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) : 0 ≤ (M₁ * M₂).trace := by
  classical
  set C := CFC.sqrt M₂
  have hCC : C * Cᵀ = M₂ := by
    rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₂)).isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self M₂ h₂.nonneg
  rw [← hCC, ← Matrix.mul_assoc M₁ C Cᵀ, Matrix.trace_mul_cycle, Matrix.trace]
  exact Finset.sum_nonneg fun _ _ ↦ (posSemidef_transpose_mul_mul C h₁).diag_nonneg
private lemma mul_eq_zero_of_transpose_mul_mul_mul_trace_eq_zero
    {n m : Type*} [Fintype n] [Fintype m] {Δ : Matrix m n ℝ} {S : Matrix m m ℝ}
    {Gram : Matrix n n ℝ} (hS : S.PosDef) (hGram : Gram.PosDef)
    (htr : ((Δᵀ * S * Δ) * Gram).trace = 0) : Δ * Gram = 0 := by
  classical
  set C := CFC.sqrt Gram
  have hCC : C * Cᵀ = Gram := by
    rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Gram)).isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self Gram hGram.posSemidef.nonneg
  rw [← hCC, ← Matrix.mul_assoc (Δᵀ * S * Δ) C Cᵀ, Matrix.trace_mul_cycle,
    show Cᵀ * (Δᵀ * S * Δ) * C = (Δ * C)ᵀ * S * (Δ * C) by
      rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]] at htr
  have hN_psd := posSemidef_transpose_mul_mul (Δ * C) hS.posSemidef
  have hdiag : ∀ j : n, ((Δ * C)ᵀ * S * (Δ * C)) j j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hN_psd.diag_nonneg).mp
      (show (∑ k : n, ((Δ * C)ᵀ * S * (Δ * C)) k k) = 0 from htr) j (Finset.mem_univ j)
  have hΔC : Δ * C = 0 := by
    ext i j; set M := Δ * C; set v : m → ℝ := fun r ↦ M r j
    have hcol : v ⬝ᵥ (S *ᵥ v) = 0 := by
      have hjj : (Mᵀ * S * M) j j = 0 := hdiag j
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hjj
      simp_rw [Finset.sum_mul, mul_assoc] at hjj; rw [Finset.sum_comm] at hjj
      simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, v] using hjj
    have hv0 : v = 0 := hS.mulVec_injective (by
      rw [Matrix.mulVec_zero]
      exact hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa [star_trivial] using hcol))
    exact congrFun hv0 i
  rw [← hCC, ← Matrix.mul_assoc, hΔC, Matrix.zero_mul]
private lemma posDef_fin_one {a : ℝ} (ha : 0 < a) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; simp [h])
  simpa [dotProduct, Matrix.mulVec, sq, mul_left_comm] using mul_pos ha (sq_pos_of_ne_zero hx0)
private lemma inv_fin_one {a : ℝ} (ha : a ≠ 0) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = Matrix.of ![![a⁻¹]] := by
  refine Matrix.inv_eq_left_inv (Matrix.ext fun i j ↦ ?_); fin_cases i; fin_cases j
  simp [Matrix.mul_apply, inv_mul_cancel₀ ha]
private lemma posDef_fin_two_symm {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (Matrix.of ![![a, b], ![b, c]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h, hx1])
    rw [hx1]; nlinarith [sq_pos_of_ne_zero hx0]
  · have : 0 < (a * c - b ^ 2) * x 1 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1)
    nlinarith [sq_nonneg (a * x 0 + b * x 1)]
end PrivateHelpers

/-! ### Section 1: Backward Dynamic Programming Value & Policy Recursions -/

section BackwardDynamicProgramming

section ValueAndPolicyRecursions

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Reverse-indexed backward Lyapunov cost-to-go sequence initialized at `0 ↦ QN`. -/
def rhpgLyapBack (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) : ℕ → Matrix n n ℝ
  | 0 => QN
  | k + 1 => Matrix.lyapunovStep A B Q R (Ktilde (N - (k + 1))) (rhpgLyapBack A B Q R QN N Ktilde k)
theorem rhpgLyapBack_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) :
    rhpgLyapBack A B Q R QN N Ktilde =
      Nat.rec QN (fun k Pk ↦ Matrix.lyapunovStep A B Q R (Ktilde (N - (k + 1))) Pk) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [rhpgLyapBack, ih]
@[simp, grind =] lemma rhpgLyapBack_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktilde : ℕ → Matrix m n ℝ) : rhpgLyapBack A B Q R QN N Ktilde 0 = QN := rfl
@[simp, grind =] lemma rhpgLyapBack_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktilde : ℕ → Matrix m n ℝ) (k : ℕ) :
    rhpgLyapBack A B Q R QN N Ktilde (k + 1) =
      Matrix.lyapunovStep A B Q R (Ktilde (N - (k + 1))) (rhpgLyapBack A B Q R QN N Ktilde k) := rfl
theorem isSymm_rhpgLyapBack (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (k : ℕ) : (rhpgLyapBack A B Q R QN N Ktilde k).IsSymm := by
  induction k with
  | zero => exact hQN
  | succ k ih =>
    rw [rhpgLyapBack_succ, Matrix.lyapunovStep_def]
    exact ((isSymm_transpose_mul_mul _ ih).add (isSymm_transpose_mul_mul _ hR)).add hQ
theorem posSemidef_rhpgLyapBack (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQN : QN.PosSemidef) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (k : ℕ) :
    (rhpgLyapBack A B Q R QN N Ktilde k).PosSemidef := by
  induction k with
  | zero => exact hQN
  | succ k ih =>
    rw [rhpgLyapBack_succ, Matrix.lyapunovStep_def]
    exact ((posSemidef_transpose_mul_mul _ ih).add (posSemidef_transpose_mul_mul _ hR)).add hQ

/-- Forward-indexed backward dynamic programming value matrix $\tilde{P}_t$ at stage $t$ on
horizon $N$ under policy sequence `Ktilde`. -/
def rhpgLyap (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) : Matrix n n ℝ :=
  rhpgLyapBack A B Q R QN N Ktilde (N - t)
theorem rhpgLyap_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgLyap A B Q R QN N Ktilde t = rhpgLyapBack A B Q R QN N Ktilde (N - t) := rfl
@[simp, grind =] lemma rhpgLyap_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgLyap A B Q R QN N Ktilde t = rhpgLyapBack A B Q R QN N Ktilde (N - t) := rfl
theorem rhpgLyap_self (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) :
    rhpgLyap A B Q R QN N Ktilde N = QN := by simp [rhpgLyap_apply]
theorem rhpgLyap_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) {N t : ℕ} (ht : N ≤ t) (Ktilde : ℕ → Matrix m n ℝ) :
    rhpgLyap A B Q R QN N Ktilde t = QN := by
  rw [rhpgLyap_apply, Nat.sub_eq_zero_of_le ht, rhpgLyapBack_zero]

/-- One-step backward Lyapunov recursion $\tilde{P}_t = \mathcal{L}_{\tilde{K}_t}(\tilde{P}_{t+1})$
for all $t < N$. -/
theorem rhpgLyap_step (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) {N t : ℕ} (ht : t < N) (Ktilde : ℕ → Matrix m n ℝ) :
    rhpgLyap A B Q R QN N Ktilde t =
      Matrix.lyapunovStep A B Q R (Ktilde t) (rhpgLyap A B Q R QN N Ktilde (t + 1)) := by
  rw [rhpgLyap_apply, rhpgLyap_apply, show N - t = (N - (t + 1)) + 1 by omega,
    rhpgLyapBack_succ, show N - ((N - (t + 1)) + 1) = t by omega]
theorem isSymm_rhpgLyap (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) : (rhpgLyap A B Q R QN N Ktilde t).IsSymm :=
  isSymm_rhpgLyapBack A B hQ hR hQN N Ktilde (N - t)
theorem posSemidef_rhpgLyap (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQN : QN.PosSemidef) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    (rhpgLyap A B Q R QN N Ktilde t).PosSemidef :=
  posSemidef_rhpgLyapBack A B hQ hR hQN N Ktilde (N - t)
theorem posDef_rhpgLyap (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    (hQN : QN.PosSemidef) {N t : ℕ} (ht : t < N) (Ktilde : ℕ → Matrix m n ℝ) :
    (rhpgLyap A B Q R QN N Ktilde t).PosDef := by
  rw [rhpgLyap_step A B Q R QN ht Ktilde, Matrix.lyapunovStep_def]
  exact hQ.posSemidef_add ((posSemidef_transpose_mul_mul (A - B * Ktilde t)
    (posSemidef_rhpgLyap A B hQ.posSemidef hR hQN N Ktilde (t + 1))).add
    (posSemidef_transpose_mul_mul (Ktilde t) hR))
theorem posDef_rhpgLyap_of_posDef (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    (hQN : QN.PosDef) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    (rhpgLyap A B Q R QN N Ktilde t).PosDef := by
  by_cases ht : t < N
  · exact posDef_rhpgLyap A B hQ hR hQN.posSemidef ht Ktilde
  · rwa [rhpgLyap_of_le A B Q R QN (Nat.not_lt.mp ht) Ktilde]

section GainAndTarget
variable [DecidableEq m]

/-- Stage-$t$ optimal RHPG feedback gain $\tilde{K}_t^* = K^\star(A, B, R, \tilde{P}_{t+1})$. -/
noncomputable def rhpgOptGain (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    Matrix m n ℝ := Matrix.lqrGain A B R (rhpgLyap A B Q R QN N Ktilde (t + 1))
theorem rhpgOptGain_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgOptGain A B Q R QN N Ktilde t =
      Matrix.lqrGain A B R (rhpgLyap A B Q R QN N Ktilde (t + 1)) := rfl
@[simp, grind =] lemma rhpgOptGain_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgOptGain A B Q R QN N Ktilde t =
      Matrix.lqrGain A B R (rhpgLyap A B Q R QN N Ktilde (t + 1)) := rfl

/-- Stage-$t$ one-step Riccati target
$\tilde{P}_t^* = \mathcal{T}_{A, B, Q, R}(\tilde{P}_{t+1})$. -/
noncomputable def rhpgRiccatiTarget (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    Matrix n n ℝ := Matrix.riccatiStep A B Q R (rhpgLyap A B Q R QN N Ktilde (t + 1))
theorem rhpgRiccatiTarget_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgRiccatiTarget A B Q R QN N Ktilde t =
      Matrix.riccatiStep A B Q R (rhpgLyap A B Q R QN N Ktilde (t + 1)) := rfl
@[simp, grind =] lemma rhpgRiccatiTarget_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgRiccatiTarget A B Q R QN N Ktilde t =
      Matrix.riccatiStep A B Q R (rhpgLyap A B Q R QN N Ktilde (t + 1)) := rfl
theorem isSymm_rhpgRiccatiTarget (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    (rhpgRiccatiTarget A B Q R QN N Ktilde t).IsSymm :=
  Matrix.isSymm_riccatiStep A B hQ hR (isSymm_rhpgLyap A B hQ hR hQN N Ktilde (t + 1))
theorem posSemidef_rhpgRiccatiTarget (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    (rhpgRiccatiTarget A B Q R QN N Ktilde t).PosSemidef :=
  Matrix.posSemidef_riccatiStep A B hQ hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktilde (t + 1))
theorem posDef_rhpgRiccatiTarget (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    (rhpgRiccatiTarget A B Q R QN N Ktilde t).PosDef := by
  have hPnext := posSemidef_rhpgLyap A B hQ.posSemidef hR.posSemidef hQN N Ktilde (t + 1)
  rw [rhpgRiccatiTarget_apply, Matrix.riccatiStep_eq_joseph A B hQ.posSemidef hR hPnext, add_assoc]
  exact hQ.add_posSemidef
    ((posSemidef_transpose_mul_mul _ hR.posSemidef).add (posSemidef_transpose_mul_mul _ hPnext))

/-- Stage-$t$ policy optimization error $\delta_t := \tilde{K}_t - \tilde{K}_t^*$. -/
noncomputable def rhpgPolicyError (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    Matrix m n ℝ := Ktilde t - rhpgOptGain A B Q R QN N Ktilde t
theorem rhpgPolicyError_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgPolicyError A B Q R QN N Ktilde t = Ktilde t - rhpgOptGain A B Q R QN N Ktilde t := rfl
@[simp, grind =] lemma rhpgPolicyError_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ) :
    rhpgPolicyError A B Q R QN N Ktilde t = Ktilde t - rhpgOptGain A B Q R QN N Ktilde t := rfl

/-- Exact agreement `rhpgLyap ... t = rdeMatrix ... t` when `Ktilde s = rhpgOptGain ... s`
for all `t ≤ s < N`. -/
theorem rhpgLyap_eq_rdeMatrix_of_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) (t : ℕ)
    (heq : ∀ s, t ≤ s → s < N → Ktilde s = rhpgOptGain A B Q R QN N Ktilde s) :
    rhpgLyap A B Q R QN N Ktilde t = rdeMatrix A B Q R QN N t := by
  suffices h : ∀ k t, N - t = k →
      (∀ s, t ≤ s → s < N → Ktilde s = rhpgOptGain A B Q R QN N Ktilde s) →
      rhpgLyap A B Q R QN N Ktilde t = rdeMatrix A B Q R QN N t from h (N - t) t rfl heq
  intro k; induction k with
  | zero =>
    intro t ht _; have hle := Nat.sub_eq_zero_iff_le.mp ht
    rw [rhpgLyap_of_le A B Q R QN hle Ktilde, rdeMatrix_of_le A B Q R QN hle]
  | succ k ih =>
    intro t ht hts; have htN : t < N := by omega
    have hK : Ktilde t = Matrix.lqrGain A B R (rhpgLyap A B Q R QN N Ktilde (t + 1)) := by
      simpa only [rhpgOptGain_apply] using hts t le_rfl htN
    have hsub := Matrix.lyapunovStep_sub_riccatiStep A B hQ hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktilde (t + 1))
      (Matrix.lqrGain A B R (rhpgLyap A B Q R QN N Ktilde (t + 1)))
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_eq_zero] at hsub
    rw [rhpgLyap_step A B Q R QN htN Ktilde, hK, hsub,
      ih (t + 1) (by omega) fun s hs1 hs2 ↦ hts s (by omega) hs2, rdeMatrix_step A B Q R QN htN]

end GainAndTarget
end ValueAndPolicyRecursions

section StageSubproblem
variable {n m : Type*}

/-- Stage-$h$ policy update substituting `Kh` at stage `h` while keeping `Ktail` elsewhere. -/
def rhpgStagePolicy (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) (t : ℕ) :
    Matrix m n ℝ := if t = h then Kh else Ktail t
theorem rhpgStagePolicy_def (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) (t : ℕ) :
    rhpgStagePolicy Ktail h Kh t = if t = h then Kh else Ktail t := rfl
@[simp, grind =] lemma rhpgStagePolicy_apply (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (Kh : Matrix m n ℝ) (t : ℕ) :
    rhpgStagePolicy Ktail h Kh t = if t = h then Kh else Ktail t := rfl
theorem rhpgStagePolicy_self (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) :
    rhpgStagePolicy Ktail h Kh h = Kh := by simp
theorem rhpgStagePolicy_of_ne (Ktail : ℕ → Matrix m n ℝ) {h t : ℕ} (Kh : Matrix m n ℝ)
    (ht : t ≠ h) : rhpgStagePolicy Ktail h Kh t = Ktail t := by simp [ht]

variable [Fintype n] [Fintype m]

/-- Stage-$h$ RHPG subproblem objective $J_h(K_h)$ over the remaining horizon $N - h$ from
initial covariance $S_0$ (`algorithm.tex` §3.2, Eq. `(3.2)`). -/
def rhpgStageCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN S₀ : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) : ℝ :=
  let Ksub : ℕ → Matrix m n ℝ := fun s ↦ if s = 0 then Kh else Ktail (h + s)
  (∑ s ∈ Finset.range (N - h),
      ((Q + (Ksub s)ᵀ * R * Ksub s) * closedLoopGramianTV A B Ksub S₀ s).trace) +
    (QN * closedLoopGramianTV A B Ksub S₀ (N - h)).trace
theorem rhpgStageCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) :
    rhpgStageCost A B Q R QN S₀ N Ktail h Kh =
      finiteLqrCost A B Q R QN S₀ (N - h) (fun s ↦ if s = 0 then Kh else Ktail (h + s)) := rfl
@[simp, grind =] lemma rhpgStageCost_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) :
    rhpgStageCost A B Q R QN S₀ N Ktail h Kh =
      finiteLqrCost A B Q R QN S₀ (N - h) (fun s ↦ if s = 0 then Kh else Ktail (h + s)) := rfl

private lemma closedLoopGramianTV_shift_one (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (S₀ : Matrix n n ℝ) (s : ℕ) :
    closedLoopGramianTV A B K S₀ (s + 1) =
      closedLoopGramianTV A B (fun r ↦ K (r + 1)) ((A - B * K 0) * S₀ * (A - B * K 0)ᵀ) s := by
  induction s with
  | zero => simp [closedLoopGramianTV_succ, closedLoopGramianTV_zero]
  | succ s ih => rw [closedLoopGramianTV_succ, ih, closedLoopGramianTV_succ]
private lemma finiteLqrCost_shift_one (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (k : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ (k + 1) K =
      ((Q + (K 0)ᵀ * R * K 0) * S₀).trace +
        finiteLqrCost A B Q R QN ((A - B * K 0) * S₀ * (A - B * K 0)ᵀ) k (fun r ↦ K (r + 1)) := by
  rw [finiteLqrCost_def, finiteLqrCost_def, Finset.sum_range_succ']
  simp_rw [closedLoopGramianTV_zero, closedLoopGramianTV_shift_one]; ring
private lemma trace_lyapunovStep_mul (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (P S₀ : Matrix n n ℝ) :
    ((Q + Kᵀ * R * K) * S₀).trace + (P * ((A - B * K) * S₀ * (A - B * K)ᵀ)).trace =
      (Matrix.lyapunovStep A B Q R K P * S₀).trace := by
  rw [Matrix.lyapunovStep_def, ← Matrix.mul_assoc P, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.trace_add]; abel
private lemma finiteLqrCost_tail_eq_trace_rhpgLyapBack (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) :
    ∀ k ≤ N, ∀ S₀ : Matrix n n ℝ,
      finiteLqrCost A B Q R QN S₀ k (fun s ↦ Ktail (N - k + s)) =
        (rhpgLyapBack A B Q R QN N Ktail k * S₀).trace := by
  intro k; induction k with
  | zero => intro _ S₀; rw [finiteLqrCost_zero, rhpgLyapBack_zero]
  | succ k ih =>
    intro hkN S₀; rw [finiteLqrCost_shift_one]
    have hshift : (fun r ↦ Ktail (N - (k + 1) + (r + 1))) = fun r ↦ Ktail (N - k + r) := by
      ext r i j; congr 1; omega
    rw [hshift, ih (Nat.le_of_succ_le hkN), rhpgLyapBack_succ, Nat.add_zero, trace_lyapunovStep_mul]

/-- Exact quadratic trace representation
$J_h(K_h) = \mathrm{tr}(\mathcal{L}_{K_h}(\tilde{P}_{h+1}) S_0)$ for $h < N$. -/
theorem rhpgStageCost_eq_trace_lyapunovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) :
    rhpgStageCost A B Q R QN S₀ N Ktail h Kh =
      (Matrix.lyapunovStep A B Q R Kh (rhpgLyap A B Q R QN N Ktail (h + 1)) * S₀).trace := by
  set k : ℕ := N - (h + 1)
  rw [rhpgStageCost_apply, show N - h = k + 1 by omega, finiteLqrCost_shift_one]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have htail : (fun r ↦ Ktail (h + (r + 1))) = fun r ↦ Ktail (N - k + r) := by
    ext r i j; congr 1; omega
  rw [htail, finiteLqrCost_tail_eq_trace_rhpgLyapBack A B Q R QN N Ktail k (Nat.sub_le N (h + 1)),
    rhpgLyap_apply, show N - (h + 1) = k from rfl, trace_lyapunovStep_mul]

section StageSubproblemOptimality
variable [DecidableEq m]

/-- Completion-of-squares decomposition of $J_h(K_h)$ around $\tilde{K}_h^*$ for $h < N$. -/
theorem rhpgStageCost_eq_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (S₀ : Matrix n n ℝ)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) :
    rhpgStageCost A B Q R QN S₀ N Ktail h Kh =
      (rhpgRiccatiTarget A B Q R QN N Ktail h * S₀).trace +
        (((Kh - rhpgOptGain A B Q R QN N Ktail h)ᵀ *
            Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1)) *
            (Kh - rhpgOptGain A B Q R QN N Ktail h)) * S₀).trace := by
  rw [rhpgStageCost_eq_trace_lyapunovStep A B Q R QN S₀ hh Ktail Kh, rhpgRiccatiTarget_apply,
    rhpgOptGain_apply, eq_add_of_sub_eq' (Matrix.lyapunovStep_sub_riccatiStep A B hQ hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)) Kh),
    Matrix.add_mul, Matrix.trace_add]

/-- Global optimality of `rhpgOptGain A B Q R QN N Ktail h` when `S₀.PosSemidef`. -/
theorem rhpgStageCost_opt_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosSemidef)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) :
    rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h) ≤
      rhpgStageCost A B Q R QN S₀ N Ktail h Kh := by
  rw [rhpgStageCost_eq_completion_of_squares A B hQ hR hQN S₀ hh Ktail _,
    rhpgStageCost_eq_completion_of_squares A B hQ hR hQN S₀ hh Ktail Kh]
  simp only [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero]
  exact le_add_of_nonneg_right (trace_mul_nonneg_of_posSemidef
    (posSemidef_transpose_mul_mul _ (Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))).posSemidef) hS₀)

/-- Unique global minimization of `rhpgStageCost` at `rhpgOptGain` when `S₀.PosDef`. -/
theorem rhpgStageCost_eq_opt_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (hS₀ : S₀.PosDef)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) :
    rhpgStageCost A B Q R QN S₀ N Ktail h Kh =
        rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h) ↔
      Kh = rhpgOptGain A B Q R QN N Ktail h := by
  classical
  rw [rhpgStageCost_eq_completion_of_squares A B hQ hR hQN S₀ hh Ktail Kh,
    rhpgStageCost_eq_completion_of_squares A B hQ hR hQN S₀ hh Ktail _]
  simp only [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero,
    add_eq_left]
  refine ⟨fun htr ↦ ?_, fun heq ↦ by rw [heq]; simp⟩
  have hmul := mul_eq_zero_of_transpose_mul_mul_mul_trace_eq_zero
    (Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))) hS₀ htr
  exact sub_eq_zero.mp (by
    rw [← Matrix.mul_one (Kh - _),
      ← Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₀.isUnit),
      ← Matrix.mul_assoc, hmul, Matrix.zero_mul])

end StageSubproblemOptimality
end StageSubproblem
end BackwardDynamicProgramming

/-! ### Section 2: Appendix B Exact Identities & Theorem 3.2 (`theorem_LQR_DP`) -/

section AppendixBAndTheoremLQRDP
section ExactIdentities
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Appendix B Eq. (B.15) exact excess identity**:
$\tilde{P}_t - \tilde{P}_t^* = \delta_t^\top (R + B^\top \tilde{P}_{t+1} B) \delta_t$
for $t < N$. -/
theorem rhpgLyap_sub_rhpgRiccatiTarget (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) {t : ℕ} (ht : t < N) :
    rhpgLyap A B Q R QN N Ktilde t - rhpgRiccatiTarget A B Q R QN N Ktilde t =
      (rhpgPolicyError A B Q R QN N Ktilde t)ᵀ *
        Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktilde (t + 1)) *
        rhpgPolicyError A B Q R QN N Ktilde t := by
  rw [rhpgLyap_step A B Q R QN ht Ktilde, rhpgRiccatiTarget_apply, rhpgPolicyError_apply,
    rhpgOptGain_apply]
  exact Matrix.lyapunovStep_sub_riccatiStep A B hQ hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktilde (t + 1)) (Ktilde t)

/-- **Appendix B Eq. (B.13) Woodbury difference identity**:
$P_t^* - \tilde{P}_t^* = A^\top (I + \tilde{P}_{t+1} B R^{-1} B^\top)^{-1}
(P_{t+1}^* - \tilde{P}_{t+1}) (A - B K_t^*)$ for $t < N$. -/
theorem rdeMatrix_sub_rhpgRiccatiTarget_woodbury [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) {t : ℕ} (ht : t < N) :
    rdeMatrix A B Q R QN N t - rhpgRiccatiTarget A B Q R QN N Ktilde t =
      Aᵀ * (1 + rhpgLyap A B Q R QN N Ktilde (t + 1) * B * R⁻¹ * Bᵀ)⁻¹ *
        (rdeMatrix A B Q R QN N (t + 1) - rhpgLyap A B Q R QN N Ktilde (t + 1)) *
        (A - B * finiteOptGain A B Q R QN N t) := by
  set P1 := rdeMatrix A B Q R QN N (t + 1); set P2 := rhpgLyap A B Q R QN N Ktilde (t + 1)
  have hP1 := posSemidef_rdeMatrix A B hQ hR hQN N (t + 1)
  have hP2 := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktilde (t + 1)
  have hK2T : (A - B * Matrix.lqrGain A B R P2)ᵀ =
      Aᵀ * (1 - P2 * B * (R + Bᵀ * P2 * B)⁻¹ * Bᵀ) := by
    have hS2 : ((Matrix.lqrControlHessian B R P2)⁻¹)ᵀ = (Matrix.lqrControlHessian B R P2)⁻¹ :=
      (Matrix.isSymm_lqrControlHessian B hR.isHermitian.isSymm hP2.isHermitian.isSymm).inv.eq
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.lqrGain_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP2.isHermitian.isSymm.eq, hS2, Matrix.lqrControlHessian_def]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; rfl
  rw [rdeMatrix_step A B Q R QN ht, rhpgRiccatiTarget_apply, finiteOptGain_apply]
  change Matrix.riccatiStep A B Q R P1 - Matrix.riccatiStep A B Q R P2 =
    Aᵀ * (1 + P2 * B * R⁻¹ * Bᵀ)⁻¹ * (P1 - P2) * (A - B * Matrix.lqrGain A B R P1)
  rw [Matrix.riccatiStep_sub_riccatiStep_eq_bilinear A B Q hR hP1 hP2, hK2T,
    Matrix.woodbury_sub_inv_mul B hP2 hR]

/-- **Loewner sandwich bounds relative to a DARE fixed point `Pstar`**:
$0 \preceq \tilde{P}_t - P^* \preceq (A - B K^*)^\top (\tilde{P}_{t+1} - P^*) (A - B K^*) +
\delta_t^\top (R + B^\top \tilde{P}_{t+1} B) \delta_t$. -/
theorem rhpgLyap_sub_dare_bounds (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) :
    (∀ t, (rhpgLyap A B Q R QN N Ktilde t - Pstar).PosSemidef) ∧
      ∀ t < N,
        (rhpgLyap A B Q R QN N Ktilde t - Pstar).PosSemidef ∧
          (((A - B * Matrix.lqrGain A B R Pstar)ᵀ *
              (rhpgLyap A B Q R QN N Ktilde (t + 1) - Pstar) *
              (A - B * Matrix.lqrGain A B R Pstar) +
            (rhpgPolicyError A B Q R QN N Ktilde t)ᵀ *
              Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktilde (t + 1)) *
              (rhpgPolicyError A B Q R QN N Ktilde t)) -
            (rhpgLyap A B Q R QN N Ktilde t - Pstar)).PosSemidef := by
  have hpsd_all : ∀ t, (rhpgLyap A B Q R QN N Ktilde t - Pstar).PosSemidef := by
    suffices h : ∀ d t, N - t = d → (rhpgLyap A B Q R QN N Ktilde t - Pstar).PosSemidef from
      fun t ↦ h (N - t) t rfl
    intro d; induction d with
    | zero => intro t ht; rwa [rhpgLyap_of_le A B Q R QN (Nat.sub_eq_zero_iff_le.mp ht) Ktilde]
    | succ d ih =>
      intro t ht; rw [rhpgLyap_step A B Q R QN (by omega) Ktilde]
      exact (Matrix.lyapunovStep_sub_dare_bounds A B hQ hR hP hdare (ih (t + 1) (by omega)) _).1
  refine ⟨hpsd_all, fun t ht ↦ ?_⟩
  rw [rhpgLyap_step A B Q R QN ht Ktilde, rhpgPolicyError_apply, rhpgOptGain_apply]
  exact Matrix.lyapunovStep_sub_dare_bounds A B hQ hR hP hdare (hpsd_all (t + 1)) (Ktilde t)

end ExactIdentities
section ScopedTheoremLQRDP
open scoped Matrix.Norms.L2Operator

/-- $P^*$-congruence normalized error norm $\|(P^*)^{-1/2} M (P^*)^{-1/2}\|_2$. -/
noncomputable def rhpgNormError {n : Type*} [Fintype n] [DecidableEq n]
    (Pstar M : Matrix n n ℝ) : ℝ := ‖(CFC.sqrt Pstar)⁻¹ * M * (CFC.sqrt Pstar)⁻¹‖
theorem rhpgNormError_def {n : Type*} [Fintype n] [DecidableEq n] (Pstar M : Matrix n n ℝ) :
    rhpgNormError Pstar M = ‖(CFC.sqrt Pstar)⁻¹ * M * (CFC.sqrt Pstar)⁻¹‖ := rfl
@[simp, grind =] lemma rhpgNormError_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Pstar M : Matrix n n ℝ) :
    rhpgNormError Pstar M = ‖(CFC.sqrt Pstar)⁻¹ * M * (CFC.sqrt Pstar)⁻¹‖ := rfl

section HorizonAndTol
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty m]

/-- Horizon threshold $N_0^{\mathrm{DP}}(\varepsilon)$ for `theorem_LQR_DP`. -/
noncomputable def rhpgHorizon (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (ε : ℝ) : ℝ :=
  let AKstar := A - B * Matrix.lqrGain A B R Pstar
  (1 / 2 : ℝ) * (Real.log (2 * rhpgNormError Pstar (QN - Pstar) *
      max (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖) 1 / (ε * hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) /
    Real.log (1 / Matrix.weightedOpNorm Pstar AKstar)) + 1
theorem rhpgHorizon_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (ε : ℝ) :
    rhpgHorizon A B R QN Pstar hR ε =
      let AKstar := A - B * Matrix.lqrGain A B R Pstar
      (1 / 2 : ℝ) * (Real.log (2 * rhpgNormError Pstar (QN - Pstar) *
          max (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖) 1 / (ε * hR.isHermitian.eigenvalues₀
            ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) /
        Real.log (1 / Matrix.weightedOpNorm Pstar AKstar)) + 1 := rfl
@[simp, grind =] lemma rhpgHorizon_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (ε : ℝ) :
    rhpgHorizon A B R QN Pstar hR ε =
      let AKstar := A - B * Matrix.lqrGain A B R Pstar
      (1 / 2 : ℝ) * (Real.log (2 * rhpgNormError Pstar (QN - Pstar) *
          max (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖) 1 / (ε * hR.isHermitian.eigenvalues₀
            ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) /
        Real.log (1 / Matrix.weightedOpNorm Pstar AKstar)) + 1 := rfl

/-- Per-stage policy optimization error tolerance $\delta_{\mathrm{tol}}(\varepsilon)$. -/
noncomputable def rhpgErrorTol (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (ε : ℝ) : ℝ :=
  let AKstar := A - B * Matrix.lqrGain A B R Pstar
  let r := Matrix.weightedOpNorm Pstar AKstar
  let target := min 1 ((ε * hR.isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
    max (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖) 1)
  let hessCap := ‖R‖ + ‖B‖ ^ 2 * ‖Pstar‖ * (rhpgNormError Pstar (QN - Pstar) + 2)
  min (ε / 2) (√(((1 - r ^ 2) * (target / 2)) / (‖Pstar⁻¹‖ * hessCap)))
theorem rhpgErrorTol_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (ε : ℝ) :
    rhpgErrorTol A B R QN Pstar hR ε =
      let AKstar := A - B * Matrix.lqrGain A B R Pstar
      let r := Matrix.weightedOpNorm Pstar AKstar
      let target := min 1 ((ε * hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        max (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖) 1)
      let hessCap := ‖R‖ + ‖B‖ ^ 2 * ‖Pstar‖ * (rhpgNormError Pstar (QN - Pstar) + 2)
      min (ε / 2) (√(((1 - r ^ 2) * (target / 2)) / (‖Pstar⁻¹‖ * hessCap))) := rfl
end HorizonAndTol

private lemma l2_opNorm_pos_of_posDef {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {M : Matrix k k ℝ} (hM : M.PosDef) : 0 < ‖M‖ := by
  obtain ⟨i⟩ := ‹Nonempty k›
  have hdiag : 0 < M i i := by
    simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply,
      one_mul] using hM.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) fun h ↦ by
        have h0 := congrFun h i; simp at h0
  exact hdiag.trans_le ((le_abs_self _).trans (Matrix.norm_apply_le_l2_opNorm M i i))

/-- Strict positivity of `rhpgErrorTol` when $Q \succ 0$, $R \succ 0$, $P^* \succeq 0$ solves the
DARE, and $\varepsilon > 0$. -/
theorem rhpgErrorTol_pos
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar : Matrix n n ℝ} (QN : Matrix n n ℝ) (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : Pstar.PosSemidef) (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {ε : ℝ} (hε : 0 < ε) : 0 < rhpgErrorTol A B R QN Pstar hR ε := by
  have hP_pos := Matrix.posDef_of_dare_of_posDef hQ hR hP hdare
  have hr_nn := Matrix.weightedOpNorm_nonneg Pstar (A - B * Matrix.lqrGain A B R Pstar)
  have hr_lt := Matrix.weightedOpNorm_closedLoop_lt_one_of_dare hQ hR hP hdare
  have h1r2 : 0 < 1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ^ 2 := by
    nlinarith
  have htarget : 0 < min 1 ((ε * hR.isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
      max (2 * ‖Pstar‖ * ‖A - B * Matrix.lqrGain A B R Pstar‖ * ‖B‖) 1) :=
    lt_min zero_lt_one (div_pos (mul_pos hε (eigenvalues₀_last_pos' hR)) (by positivity))
  have hPinv_pos := l2_opNorm_pos_of_posDef hP_pos.inv; have hR_pos := l2_opNorm_pos_of_posDef hR
  have hhess : 0 < ‖R‖ + ‖B‖ ^ 2 * ‖Pstar‖ * (rhpgNormError Pstar (QN - Pstar) + 2) := by
    have : 0 ≤ rhpgNormError Pstar (QN - Pstar) := norm_nonneg _; positivity
  rw [rhpgErrorTol_def]; exact lt_min (by linarith) (Real.sqrt_pos.mpr
    (div_pos (mul_pos h1r2 (div_pos htarget zero_lt_two)) (mul_pos hPinv_pos hhess)))

private lemma l2_opNorm_sub_dare_le_mul_rhpgNormError {n : Type*} [Fintype n] [DecidableEq n]
    {Pstar M : Matrix n n ℝ} (hP : Pstar.PosDef) :
    ‖M - Pstar‖ ≤ ‖Pstar‖ * rhpgNormError Pstar (M - Pstar) := by
  set S := CFC.sqrt Pstar
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp hP.posDef_cfcSqrt.1.isUnit
  have hfac : M - Pstar = S * (S⁻¹ * (M - Pstar) * S⁻¹) * S := by
    rw [Matrix.mul_assoc S ((S⁻¹ * (M - Pstar)) * S⁻¹) S,
      Matrix.mul_assoc (S⁻¹ * (M - Pstar)) S⁻¹ S, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one,
      ← Matrix.mul_assoc S S⁻¹ (M - Pstar), Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul]
  have hS_sq : ‖S‖ ^ 2 = ‖Pstar‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self S,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Pstar)).isHermitian.isSymm.eq,
      CFC.sqrt_mul_sqrt_self Pstar hP.posSemidef.nonneg]
  rw [rhpgNormError_apply, ← hS_sq]
  calc ‖M - Pstar‖ = ‖S * (S⁻¹ * (M - Pstar) * S⁻¹) * S‖ := by conv_lhs => rw [hfac]
    _ ≤ (‖S‖ * ‖S⁻¹ * (M - Pstar) * S⁻¹‖) * ‖S‖ := (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖S‖ ^ 2 * ‖S⁻¹ * (M - Pstar) * S⁻¹‖ := by ring

private lemma l2_opNorm_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.PosSemidef) (x : n → ℝ) : x ⬝ᵥ (E *ᵥ x) ≤ ‖E‖ * (x ⬝ᵥ x) := by
  by_cases hn : Nonempty n
  · rw [Matrix.l2_opNorm_eq_eigenvalues₀_zero hE]
    have hr := hE.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
      (WithLp.toLp 2 x)
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
    have hinner : ⟪WithLp.toLp 2 x, E.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (E *ᵥ x) := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        Matrix.inner_toEuclideanCLM E (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    rwa [hnorm, hinner] at hr
  · have : IsEmpty n := not_nonempty_iff.mp hn; simp
private lemma l2_opNorm_mulVec_sq {k n : Type*} [Fintype k] [Fintype n] [DecidableEq n]
    (M : Matrix k n ℝ) (x : n → ℝ) : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ ^ 2 * (x ⬝ᵥ x) := by
  have h1 : ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (M *ᵥ x))
  have h2 : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  calc (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 := h1.symm
    _ ≤ (‖M‖ * ‖WithLp.toLp 2 x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec (WithLp.toLp 2 x)) 2
    _ = ‖M‖ ^ 2 * (x ⬝ᵥ x) := by rw [mul_pow, h2]
private lemma dotProduct_conj_mulVec {k n : Type*} [Fintype k] [Fintype n]
    (M : Matrix k n ℝ) (S : Matrix k k ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ, Matrix.vecMul_transpose]
private lemma rhpgNormError_le_of_loewner_step {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {Pstar AKstar Pt Pnext : Matrix n n ℝ} {St : Matrix m m ℝ} {δt : Matrix m n ℝ}
    (hP_pos : Pstar.PosDef) (hSt_psd : St.PosSemidef)
    (hlo : (Pt - Pstar).PosSemidef) (hnext : (Pnext - Pstar).PosSemidef)
    (hhi : ((AKstarᵀ * (Pnext - Pstar) * AKstar + δtᵀ * St * δt) - (Pt - Pstar)).PosSemidef) :
    rhpgNormError Pstar (Pt - Pstar) ≤
      Matrix.weightedOpNorm Pstar AKstar ^ 2 * rhpgNormError Pstar (Pnext - Pstar) +
        ‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2 := by
  have hS := hP_pos.posDef_cfcSqrt.1; set S := CFC.sqrt Pstar
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hEt_psd : (S⁻¹ * (Pt - Pstar) * S⁻¹).PosSemidef := by
    nth_rewrite 1 [← hSinv_symm]; exact posSemidef_transpose_mul_mul S⁻¹ hlo
  have hEnext_psd : (S⁻¹ * (Pnext - Pstar) * S⁻¹).PosSemidef := by
    nth_rewrite 1 [← hSinv_symm]; exact posSemidef_transpose_mul_mul S⁻¹ hnext
  have hSinv_norm : ‖S⁻¹‖ ^ 2 = ‖Pstar⁻¹‖ := by
    have hSinv_sq : S⁻¹ * S⁻¹ = Pstar⁻¹ := (Matrix.inv_eq_left_inv (by
      rw [← CFC.sqrt_mul_sqrt_self Pstar hP_pos.posSemidef.nonneg, ← Matrix.mul_assoc,
        Matrix.mul_assoc S⁻¹ S⁻¹ S, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hS_det])).symm
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self S⁻¹,
      Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_symm, hSinv_sq]
  have hC_nn : 0 ≤ Matrix.weightedOpNorm Pstar AKstar ^ 2 * rhpgNormError Pstar (Pnext - Pstar) +
      ‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2 := by
    have := Matrix.weightedOpNorm_nonneg Pstar AKstar
    have : 0 ≤ rhpgNormError Pstar (Pnext - Pstar) := norm_nonneg _; positivity
  rw [rhpgNormError_apply]
  refine Matrix.l2_opNorm_le_of_posSemidef_quad hEt_psd hC_nn fun x ↦ ?_
  let y : n → ℝ := S⁻¹ *ᵥ x
  have hEt_x : x ⬝ᵥ ((S⁻¹ * (Pt - Pstar) * S⁻¹) *ᵥ x) = y ⬝ᵥ ((Pt - Pstar) *ᵥ y) := by
    nth_rewrite 1 [← hSinv_symm]; exact dotProduct_conj_mulVec S⁻¹ (Pt - Pstar) x
  have hquad_hi : y ⬝ᵥ ((Pt - Pstar) *ᵥ y) ≤
      (AKstar *ᵥ y) ⬝ᵥ ((Pnext - Pstar) *ᵥ (AKstar *ᵥ y)) + (δt *ᵥ y) ⬝ᵥ (St *ᵥ (δt *ᵥ y)) := by
    have h0 : 0 ≤ y ⬝ᵥ (((AKstarᵀ * (Pnext - Pstar) * AKstar + δtᵀ * St * δt) -
        (Pt - Pstar)) *ᵥ y) := by simpa only [star_trivial] using hhi.dotProduct_mulVec_nonneg y
    rwa [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, sub_nonneg,
      dotProduct_conj_mulVec AKstar, dotProduct_conj_mulVec δt] at h0
  have h1 : (AKstar *ᵥ y) ⬝ᵥ ((Pnext - Pstar) *ᵥ (AKstar *ᵥ y)) ≤
      (Matrix.weightedOpNorm Pstar AKstar ^ 2 * rhpgNormError Pstar (Pnext - Pstar)) *
        (x ⬝ᵥ x) := by
    let M := S * AKstar * S⁻¹
    have hSinv_Mx : S⁻¹ *ᵥ (M *ᵥ x) = AKstar *ᵥ y := by
      dsimp only [M, y]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc S⁻¹ (S * AKstar) S⁻¹,
        ← Matrix.mul_assoc S⁻¹ S AKstar, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    have hdot : (AKstar *ᵥ y) ⬝ᵥ ((Pnext - Pstar) *ᵥ (AKstar *ᵥ y)) =
        (M *ᵥ x) ⬝ᵥ ((S⁻¹ * (Pnext - Pstar) * S⁻¹) *ᵥ (M *ᵥ x)) := by
      have hconj := dotProduct_conj_mulVec S⁻¹ (Pnext - Pstar) (M *ᵥ x)
      rw [hSinv_Mx, hSinv_symm] at hconj; exact hconj.symm
    rw [hdot, Matrix.weightedOpNorm_def, rhpgNormError_apply]
    calc (M *ᵥ x) ⬝ᵥ ((S⁻¹ * (Pnext - Pstar) * S⁻¹) *ᵥ (M *ᵥ x))
        ≤ ‖S⁻¹ * (Pnext - Pstar) * S⁻¹‖ * (‖M‖ ^ 2 * (x ⬝ᵥ x)) :=
          (l2_opNorm_quad_le hEnext_psd _).trans
            (mul_le_mul_of_nonneg_left (l2_opNorm_mulVec_sq M x) (norm_nonneg _))
      _ = (‖M‖ ^ 2 * ‖S⁻¹ * (Pnext - Pstar) * S⁻¹‖) * (x ⬝ᵥ x) := by ring
  have h2 : (δt *ᵥ y) ⬝ᵥ (St *ᵥ (δt *ᵥ y)) ≤ (‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2) * (x ⬝ᵥ x) := by
    calc (δt *ᵥ y) ⬝ᵥ (St *ᵥ (δt *ᵥ y))
        ≤ ‖St‖ * (‖δt‖ ^ 2 * (y ⬝ᵥ y)) := (l2_opNorm_quad_le hSt_psd _).trans
            (mul_le_mul_of_nonneg_left (l2_opNorm_mulVec_sq δt y) (norm_nonneg _))
      _ ≤ ‖St‖ * (‖δt‖ ^ 2 * (‖S⁻¹‖ ^ 2 * (x ⬝ᵥ x))) := by gcongr; exact l2_opNorm_mulVec_sq S⁻¹ x
      _ = (‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2) * (x ⬝ᵥ x) := by rw [hSinv_norm]; ring
  linarith
private lemma rhpgNormError_step_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) {t : ℕ} (ht : t < N) :
    rhpgNormError Pstar (rhpgLyap A B Q R QN N Ktilde t - Pstar) ≤
      Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ^ 2 *
          rhpgNormError Pstar (rhpgLyap A B Q R QN N Ktilde (t + 1) - Pstar) +
        ‖Pstar⁻¹‖ * ‖Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktilde (t + 1))‖ *
          ‖rhpgPolicyError A B Q R QN N Ktilde t‖ ^ 2 := by
  obtain ⟨hpsd_all, hsand⟩ := rhpgLyap_sub_dare_bounds A B hQ.posSemidef hR hP hdare hQN N Ktilde
  obtain ⟨hlo, hhi⟩ := hsand t ht
  exact rhpgNormError_le_of_loewner_step (Matrix.posDef_of_dare_of_posDef hQ hR hP hdare)
    (Matrix.posDef_lqrControlHessian B hR (posSemidef_rhpgLyap A B hQ.posSemidef hR.posSemidef
      (add_sub_cancel Pstar QN ▸ hP.add hQN) N Ktilde (t + 1))).posSemidef
    hlo (hpsd_all (t + 1)) hhi

/-- **Theorem 3.2 (Backward Dynamic Programming Bias & Policy Recovery)**: under $Q \succ 0$,
$R \succ 0$, DARE solution $P^* \succeq 0$, $Q_N \succeq P^*$,
$N \ge \max\{1, N_0^{\mathrm{DP}}(\varepsilon)\}$, and
$\|\delta_h\|_2 \le \delta_{\mathrm{tol}}(\varepsilon)$ for all $h < N$, we have
$\|\tilde{K}_0 - K^*\|_2 \le \varepsilon$. -/
theorem theorem_LQR_DP
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (Ktilde : ℕ → Matrix m n ℝ)
    (hδ : ∀ h < N, ‖rhpgPolicyError A B Q R QN N Ktilde h‖ ≤ rhpgErrorTol A B R QN Pstar hR ε) :
    ‖Ktilde 0 - Matrix.lqrGain A B R Pstar‖ ≤ ε := by
  have hP_pos := Matrix.posDef_of_dare_of_posDef hQ hR hP hdare
  set Ptilde := rhpgLyap A B Q R QN N Ktilde; set δ := rhpgPolicyError A B Q R QN N Ktilde
  set Kstar := Matrix.lqrGain A B R Pstar; set AKstar := A - B * Kstar
  set r := Matrix.weightedOpNorm Pstar AKstar; set eN := rhpgNormError Pstar (QN - Pstar)
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set M := max (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖) 1; set L := (ε * rmin) / M
  set target := min 1 L; set hessCap := ‖R‖ + ‖B‖ ^ 2 * ‖Pstar‖ * (eN + 2)
  set tol := rhpgErrorTol A B R QN Pstar hR ε
  have hrmin_pos := eigenvalues₀_last_pos' hR; have hM_pos : 0 < M := by positivity
  have hL_pos : 0 < L := div_pos (mul_pos hε hrmin_pos) hM_pos
  have hr_nn := Matrix.weightedOpNorm_nonneg Pstar AKstar
  have hr_lt := Matrix.weightedOpNorm_closedLoop_lt_one_of_dare hQ hR hP hdare
  have heN_nn : 0 ≤ eN := norm_nonneg _
  have htol_nn := (rhpgErrorTol_pos A B QN hQ hR hP hdare hε).le
  have htol_le_eps : tol ≤ ε / 2 := by dsimp [tol]; rw [rhpgErrorTol_def]; exact min_le_left _ _
  have htol_sq : ‖Pstar⁻¹‖ * hessCap * tol ^ 2 ≤ (1 - r ^ 2) * (target / 2) := by
    have hPinv_pos := l2_opNorm_pos_of_posDef hP_pos.inv; have hR_pos := l2_opNorm_pos_of_posDef hR
    have hhess_pos : 0 < hessCap := by dsimp only [hessCap]; positivity
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have htarget_nn : 0 ≤ target := le_min zero_le_one hL_pos.le
    have htol_le_sqrt : tol ≤ √(((1 - r ^ 2) * (target / 2)) / (‖Pstar⁻¹‖ * hessCap)) := by
      dsimp [tol]; rw [rhpgErrorTol_def]; exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ htol_nn htol_le_sqrt 2).trans_eq
      (Real.sq_sqrt (by positivity))) (by positivity)).trans_eq
      (by field_simp [(mul_pos hPinv_pos hhess_pos).ne'])
  set e : ℕ → ℝ := fun t ↦ rhpgNormError Pstar (Ptilde t - Pstar)
  have he_bound : ∀ d t, N - t = d → e t ≤ r ^ (2 * d) * eN + (1 - r ^ (2 * d)) * (target / 2) := by
    intro d; induction d with
    | zero => intro t ht; simp [e, eN, ht, Ptilde, rhpgLyap_apply]
    | succ d ih =>
      intro t ht; have htN : t < N := by omega
      have ih1 := ih (t + 1) (by omega)
      have he_next_le : e (t + 1) ≤ eN + 1 := by
        have := pow_nonneg hr_nn (2 * d); have := pow_le_one₀ hr_nn hr_lt.le (n := 2 * d)
        have : target ≤ 1 := min_le_left 1 L; nlinarith
      have hPnext_norm : ‖Ptilde (t + 1)‖ ≤ ‖Pstar‖ * (eN + 2) := by
        calc ‖Ptilde (t + 1)‖ = ‖Pstar + (Ptilde (t + 1) - Pstar)‖ := by rw [add_sub_cancel]
          _ ≤ ‖Pstar‖ + ‖Pstar‖ * e (t + 1) := (norm_add_le _ _).trans
              (add_le_add_right (l2_opNorm_sub_dare_le_mul_rhpgNormError hP_pos) _)
          _ ≤ ‖Pstar‖ + ‖Pstar‖ * (eN + 1) :=
              add_le_add_right (mul_le_mul_of_nonneg_left he_next_le (norm_nonneg _)) _
          _ = ‖Pstar‖ * (eN + 2) := by ring
      have hSnext_norm : ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ ≤ hessCap := by
        rw [Matrix.lqrControlHessian_def]
        have hBt : ‖Bᵀ‖ = ‖B‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        calc ‖R + Bᵀ * Ptilde (t + 1) * B‖ ≤ ‖R‖ + (‖Bᵀ‖ * ‖Ptilde (t + 1)‖) * ‖B‖ :=
              (norm_add_le _ _).trans (add_le_add_right ((Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) _)
          _ ≤ ‖R‖ + (‖B‖ * (‖Pstar‖ * (eN + 2))) * ‖B‖ := by rw [hBt]; gcongr
          _ = hessCap := by dsimp only [hessCap]; ring
      have hδt_sq := pow_le_pow_left₀ (norm_nonneg _) (hδ t htN) 2
      have hterm2 : ‖Pstar⁻¹‖ * ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ * ‖δ t‖ ^ 2 ≤
          (1 - r ^ 2) * (target / 2) :=
        (by gcongr : ‖Pstar⁻¹‖ * ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ * ‖δ t‖ ^ 2 ≤
          ‖Pstar⁻¹‖ * hessCap * tol ^ 2).trans htol_sq
      calc e t ≤ r ^ 2 * e (t + 1) +
              ‖Pstar⁻¹‖ * ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ * ‖δ t‖ ^ 2 :=
            rhpgNormError_step_le A B hQ hR hP hdare hQN N Ktilde htN
        _ ≤ r ^ 2 * (r ^ (2 * d) * eN + (1 - r ^ (2 * d)) * (target / 2)) +
              (1 - r ^ 2) * (target / 2) := by gcongr
        _ = r ^ (2 * (d + 1)) * eN + (1 - r ^ (2 * (d + 1))) * (target / 2) := by
            rw [show 2 * (d + 1) = 2 + 2 * d by omega, pow_add]; ring
  have hP1_sub_norm : (‖AKstar‖ * ‖B‖ / rmin) * ‖Ptilde 1 - Pstar‖ ≤ ε / 2 := by
    rcases eq_or_lt_of_le (norm_nonneg AKstar) with hAK0 | hAK_pos
    · rw [← hAK0, zero_mul, zero_div, zero_mul]; positivity
    · have hr_pos : 0 < r := by
        by_contra hle; have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hr_nn
        have := Matrix.l2_opNorm_le_sqrt_l2CondNumber_mul_weightedOpNorm hP_pos AKstar
        change ‖AKstar‖ ≤ √(Pstar.l2CondNumber) * r at this
        rw [hr0, mul_zero] at this; linarith
      have hterm1 : r ^ (2 * (N - 1)) * eN ≤ L / 2 := by
        rcases eq_or_lt_of_le heN_nn with heN0 | heN_pos
        · rw [← heN0, mul_zero]; positivity
        · rw [rhpgHorizon_def] at hN0; set k : ℕ := N - 1
          have hk_cast : (k : ℝ) = (N : ℝ) - 1 := by dsimp [k]; rw [Nat.cast_sub hN1, Nat.cast_one]
          have hdiv_le : Real.log (2 * eN * M / (ε * rmin)) / Real.log (1 / r) ≤ 2 * (k : ℝ) := by
            change (1 / 2 : ℝ) *
              (Real.log (2 * eN * M / (ε * rmin)) / Real.log (1 / r)) + 1 ≤ (N : ℝ) at hN0; linarith
          have hlog_le := (div_le_iff₀ (Real.log_pos (one_lt_one_div hr_pos hr_lt))).mp hdiv_le
          have hpow_log : Real.log (r ^ (2 * k)) ≤ Real.log ((L / 2) / eN) := by
            rw [one_div, Real.log_inv] at hlog_le
            have hinv_eq : (L / 2) / eN = (2 * eN * M / (ε * rmin))⁻¹ := by
              dsimp only [L]; field_simp [heN_pos.ne', hM_pos.ne', hε.ne', hrmin_pos.ne']
            rw [hinv_eq, Real.log_inv, Real.log_pow]; push_cast; linarith
          exact (le_div_iff₀ heN_pos).mp ((Real.log_le_log_iff (pow_pos hr_pos (2 * k))
            (div_pos (by positivity) heN_pos)).mp hpow_log)
      have he1_le : e 1 ≤ L := by
        have hb := he_bound (N - 1) 1 (by omega); have := pow_nonneg hr_nn (2 * (N - 1))
        have := pow_le_one₀ hr_nn hr_lt.le (n := 2 * (N - 1)); have : target ≤ L := min_le_right 1 L
        have : 0 ≤ target := le_min zero_le_one hL_pos.le; nlinarith
      calc (‖AKstar‖ * ‖B‖ / rmin) * ‖Ptilde 1 - Pstar‖
          ≤ (‖AKstar‖ * ‖B‖ / rmin) * (‖Pstar‖ * L) := mul_le_mul_of_nonneg_left
              ((l2_opNorm_sub_dare_le_mul_rhpgNormError hP_pos).trans
                (mul_le_mul_of_nonneg_left he1_le (norm_nonneg _))) (by positivity)
        _ = (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖ / M) * (ε / 2) := by
            dsimp only [L]; have hrne : rmin ≠ 0 := hrmin_pos.ne'; have hMne : M ≠ 0 := hM_pos.ne'
            field_simp [hrne, hMne]
        _ ≤ 1 * (ε / 2) := by gcongr; exact (div_le_one hM_pos).mpr (le_max_left _ _)
        _ = ε / 2 := one_mul _
  have hK0_opt : ‖rhpgOptGain A B Q R QN N Ktilde 0 - Kstar‖ ≤ ε / 2 := by
    rw [rhpgOptGain_apply]
    exact (Matrix.l2_opNorm_lqrGain_sub_le A B hR (posSemidef_rhpgLyap A B hQ.posSemidef
      hR.posSemidef (add_sub_cancel Pstar QN ▸ hP.add hQN) N Ktilde 1) hP).trans hP1_sub_norm
  calc ‖Ktilde 0 - Kstar‖ = ‖(Ktilde 0 - rhpgOptGain A B Q R QN N Ktilde 0) +
        (rhpgOptGain A B Q R QN N Ktilde 0 - Kstar)‖ := by congr 1; abel
    _ ≤ ε / 2 + ε / 2 :=
        (norm_add_le _ _).trans (add_le_add ((hδ 0 (by omega)).trans htol_le_eps) hK0_opt)
    _ = ε := add_halves ε

/-- **Theorem 3.2 (Closed-Loop Stability Certificate)**: under `theorem_LQR_DP`, if
$\sqrt{\kappa_{P^*}} \|B\|_2 \varepsilon < 1 - \|A - B K^*\|_*$, then $\tilde{K}_0 \in \mathcal{K}$.
-/
theorem theorem_LQR_DP_stabilizing
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (Ktilde : ℕ → Matrix m n ℝ)
    (hδ : ∀ h < N, ‖rhpgPolicyError A B Q R QN N Ktilde h‖ ≤ rhpgErrorTol A B R QN Pstar hR ε)
    (hball : √(Pstar.l2CondNumber) * ‖B‖ * ε <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar)) :
    Ktilde 0 ∈ stabilizingPolicies A B :=
  (Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub A B (Matrix.lqrGain A B R Pstar) (Ktilde 0)
    (Matrix.posDef_of_dare_of_posDef hQ hR hP hdare) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (theorem_LQR_DP A B hQ hR hP hdare hQN hε hN1 hN0 Ktilde hδ) (by positivity)) hball)).2

end ScopedTheoremLQRDP
end AppendixBAndTheoremLQRDP

/-! ### Section 3: Compiled-Source Discrepancy Counterexamples, Section 4 Example, and Section
5.2 -/

section ErrataCounterexamplesAndSim
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_of_mulVec_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ x : n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖M‖ ≤ c := by
  classical
  have hMtM_herm : (Mᵀ * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMtM_psd : (Mᵀ * M).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMtM_herm fun x ↦ by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact dotProduct_self_star_nonneg (M *ᵥ x)
  have hnorm_sq : ‖M‖ ^ 2 ≤ c ^ 2 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self M,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    refine Matrix.l2_opNorm_le_of_posSemidef_quad hMtM_psd (sq_nonneg c) fun x ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; exact hquad x
  nlinarith [norm_nonneg M]

/-- **Erratum 4 counterexample (`algorithm.tex`, Theorem 3.2 `\label{theorem:LQR_DP}`)**:
on `Fin 2`, `‖Ktilde 0 - Kstar‖ ≤ ε` with `ε < (1 - ‖A - B * Kstar‖_*) / ‖B‖` does not imply
`Ktilde 0 ∈ stabilizingPolicies A B` without the condition-number factor `√(κ(Pstar))`. -/
theorem erratum_theorem_3_2_stability_margin_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 2], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, -1], ![-1, 96]]
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 100]]
    let QN : Matrix (Fin 2) (Fin 2) ℝ := Pstar
    let ε : ℝ := 7 / 20
    let Ktilde : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![-(7 / 20), 0]]
    let Kstar := Matrix.lqrGain A B R Pstar
    Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef ∧
      Matrix.IsStabilizingDARE A B Q R Pstar ∧ (QN - Pstar).PosSemidef ∧
      0 < ε ∧ ε < (1 - Matrix.weightedOpNorm Pstar (A - B * Kstar)) / ‖B‖ ∧
      ‖Ktilde 0 - Kstar‖ ≤ ε ∧ ¬ (Ktilde 0 ∈ stabilizingPolicies A B) := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 2], ![0, 0]]
  set B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, -1], ![-1, 96]]
  set R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]; set ε : ℝ := 7 / 20
  set Pstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 100]]
  set Ktilde : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![-(7 / 20), 0]]
  have hstab : Matrix.IsStabilizable A B := by
    refine ⟨0, Matrix.isSchurStable_iff.mpr ?_⟩
    rw [show A - B * (0 : Matrix (Fin 1) (Fin 2) ℝ) = A by simp, ← tendsto_add_atTop_iff_nat 1]
    have hApow : ∀ k : ℕ, A ^ (k + 1) =
        Matrix.of ![![(1 / 2 : ℝ) ^ (k + 1), 2 * (1 / 2 : ℝ) ^ k], ![0, 0]] := by
      intro k; induction k with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [A]
      | succ k ih =>
        rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j
        · simp [A, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        · simp [A, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]; ring
        all_goals simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    simp_rw [hApow]; refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    fin_cases i <;> fin_cases j
    · simpa [Function.comp_def] using hhalf.comp (tendsto_add_atTop_nat 1)
    · simpa using hhalf.const_mul (2 : ℝ)
    all_goals simp
  have hQ : Q.PosDef := posDef_fin_two_symm (by norm_num) (by norm_num)
  have hR : R.PosDef := posDef_fin_one (by norm_num)
  have hPstar_psd : Pstar.PosSemidef := (posDef_fin_two_symm (by norm_num) (by norm_num)).posSemidef
  have hSinv : (R + Bᵀ * Pstar * B)⁻¹ = Matrix.of ![![1 / 101]] := by
    have hS : R + Bᵀ * Pstar * B = Matrix.of ![![101]] := by
      ext i j; fin_cases i; fin_cases j; simp [R, B, Pstar, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hS, inv_fin_one (by norm_num)]; norm_num
  have hKstar : Matrix.lqrGain A B R Pstar = Matrix.of ![![0, 0]] := by
    rw [Matrix.lqrGain_def, Matrix.lqrControlHessian_def, hSinv]
    ext i j; fin_cases i; fin_cases j <;> simp [A, B, Pstar, Matrix.mul_apply, Fin.sum_univ_two]
  have hdare : Matrix.riccatiStep A B Q R Pstar = Pstar := by
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, hSinv]
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [A, B, Q, Pstar, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hB_norm : ‖B‖ = 1 := by
    have hle : ‖B‖ ≤ 1 := l2_opNorm_le_of_mulVec_sq B zero_le_one fun x ↦ by
      simp [B, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    linarith [show (1 : ℝ) ≤ ‖B‖ by simpa [B] using Matrix.norm_apply_le_l2_opNorm B 1 0]
  have hw_le : Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ≤ 3 / 5 := by
    set S := Matrix.of ![![(1 : ℝ), 0], ![0, 10]]
    have hS_psd : S.PosSemidef := (posDef_fin_two_symm (by norm_num) (by norm_num)).posSemidef
    have hS_eq : CFC.sqrt Pstar = S := (CFC.sqrt_eq_iff Pstar S hPstar_psd.nonneg hS_psd.nonneg).mpr
      (by ext i j; fin_cases i <;> fin_cases j
          all_goals simp [Pstar, S, Matrix.mul_apply, Fin.sum_univ_two]
          norm_num)
    have hSinv_eq : (CFC.sqrt Pstar)⁻¹ = Matrix.of ![![1, 0], ![0, 1 / 10]] := by
      rw [hS_eq]; exact Matrix.inv_eq_left_inv (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two])
    rw [hS_eq] at hSinv_eq; rw [Matrix.weightedOpNorm_def, hS_eq, hSinv_eq, hKstar]
    refine l2_opNorm_le_of_mulVec_sq _ (by norm_num) fun x ↦ ?_
    simp [A, B, S, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mulVec]
    nlinarith [sq_nonneg (x 0 / 5 - x 1 / 2), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hgain_le : ‖Ktilde 0 - Matrix.lqrGain A B R Pstar‖ ≤ ε := by
    rw [hKstar]; refine l2_opNorm_le_of_mulVec_sq _ (by dsimp [ε]; norm_num) fun x ↦ ?_
    simp [Ktilde, ε, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hnot_stab : ¬ (Ktilde 0 ∈ stabilizingPolicies A B) := by
    rw [mem_stabilizingPolicies_iff]; intro hschur; set Mcl := A - B * Ktilde 0
    have hMcl_e : Mcl 0 0 = 1 / 2 ∧ Mcl 0 1 = 2 ∧ Mcl 1 0 = 7 / 20 ∧ Mcl 1 1 = 0 := by
      simp [Mcl, A, B, Ktilde]
    let v : Fin 2 → ℝ := ![1, 3 / 10]
    have hv_pow : ∀ k : ℕ, ((11 / 10 : ℝ) ^ k) * 1 ≤ ((Mcl ^ k) *ᵥ v) 0 ∧
        ((11 / 10 : ℝ) ^ k) * (3 / 10) ≤ ((Mcl ^ k) *ᵥ v) 1 := by
      intro k; induction k with
      | zero => simp [v]
      | succ k ih =>
        rw [show Mcl ^ (k + 1) = Mcl * Mcl ^ k from pow_succ' Mcl k, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hMcl_e.1, hMcl_e.2.1,
          hMcl_e.2.2.1, hMcl_e.2.2.2] at ih ⊢
        rw [pow_succ']; have : (0 : ℝ) < (11 / 10 : ℝ) ^ k := pow_pos (by norm_num) k
        exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩
    have ht0 : Tendsto (fun k : ℕ ↦ ((Mcl ^ k) *ᵥ v) 0) atTop (𝓝 0) := by
      have hpow0 := Matrix.isSchurStable_iff.mp hschur
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v] using
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow0 0) 0).mul_const (1 : ℝ)).add
          ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow0 0) 1).mul_const (3 / 10 : ℝ))
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ ((Mcl ^ k) *ᵥ v) 0 := fun k ↦ by
      have : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith [(hv_pow k).1]
    linarith [ge_of_tendsto' ht0 hge1]
  refine ⟨hstab, hQ, hR, ⟨hPstar_psd, hdare,
      Matrix.isSchurStable_closedLoop_of_dare hQ hR hPstar_psd hdare⟩,
    by rw [sub_self]; exact Matrix.PosSemidef.zero, by dsimp [ε]; norm_num, ?_, hgain_le, hnot_stab⟩
  rw [hB_norm, div_one]; dsimp [ε]; linarith

/-- **Erratum 5 counterexample (`appendix.tex`, Eq. `(B.16)` / `\label{eqn:p_contraction}`)**:
Appendix B's unweighted one-step error inequality
$\|P_t^* - \tilde{P}_t\|_2 \le \varphi \|A\|_2 \|P_{t+1}^* - \tilde{P}_{t+1}\|_2 +
\|\delta_t\|_2^2 \|S_t\|_2$
fails on `Fin 2` at $N = 3$ when $\tilde{P}_{t+1}$ and $B R^{-1} B^\top$ do not commute. -/
theorem erratum_appendix_b_p_contraction_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![7 / 8, 7 / 4], ![7 / 4, 17 / 4]]
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 5]]
    let QN : Matrix (Fin 2) (Fin 2) ℝ := Pstar
    let Ktilde : ℕ → Matrix (Fin 1) (Fin 2) ℝ :=
      fun t ↦ if t = 2 then Matrix.of ![![7 / 20, 3 / 10]] else Matrix.of ![![1 / 4, 1 / 2]]
    Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef ∧
      Matrix.IsStabilizingDARE A B Q R Pstar ∧ (QN - Pstar).PosSemidef ∧
      max (‖A - B * finiteOptGain A B Q R QN 3 0‖)
        (max (‖A - B * finiteOptGain A B Q R QN 3 1‖)
          ‖A - B * finiteOptGain A B Q R QN 3 2‖) * ‖A‖ *
        ‖rdeMatrix A B Q R QN 3 2 - rhpgLyap A B Q R QN 3 Ktilde 2‖ +
        ‖rhpgPolicyError A B Q R QN 3 Ktilde 1‖ ^ 2 *
          ‖Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN 3 Ktilde 2)‖ <
      ‖rdeMatrix A B Q R QN 3 1 - rhpgLyap A B Q R QN 3 Ktilde 1‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
  set B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![7 / 8, 7 / 4], ![7 / 4, 17 / 4]]
  set R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  set Pstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 5]]
  set Ktilde : ℕ → Matrix (Fin 1) (Fin 2) ℝ :=
    fun t ↦ if t = 2 then Matrix.of ![![7 / 20, 3 / 10]] else Matrix.of ![![1 / 4, 1 / 2]]
  set Popt := rdeMatrix A B Q R Pstar 3; set Ptilde := rhpgLyap A B Q R Pstar 3 Ktilde
  have hstab : Matrix.IsStabilizable A B := by
    refine ⟨0, Matrix.isSchurStable_iff.mpr ?_⟩
    rw [show A - B * (0 : Matrix (Fin 1) (Fin 2) ℝ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]]
    simp_rw [smul_pow, one_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hQ : Q.PosDef := posDef_fin_two_symm (by norm_num) (by norm_num)
  have hR : R.PosDef := posDef_fin_one (by norm_num)
  have hPstar_psd : Pstar.PosSemidef := (posDef_fin_two_symm (by norm_num) (by norm_num)).posSemidef
  have hS0_inv : (R + Bᵀ * Pstar * B)⁻¹ = Matrix.of ![![1 / 2]] := by
    have hS : R + Bᵀ * Pstar * B = Matrix.of ![![2]] := by
      ext i j; fin_cases i; fin_cases j; simp [R, B, Pstar, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hS, inv_fin_one (by norm_num)]; norm_num
  have hKstar : Matrix.lqrGain A B R Pstar = Matrix.of ![![1 / 4, 1 / 2]] := by
    rw [Matrix.lqrGain_def, Matrix.lqrControlHessian_def, hS0_inv]
    ext i j; fin_cases i; fin_cases j
    all_goals simp [A, B, Pstar, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdare : Matrix.riccatiStep A B Q R Pstar = Pstar := by
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, hS0_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [A, B, Q, Pstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrde_all : ∀ s, Popt s = Pstar := by
    suffices h : ∀ d s, 3 - s = d → rdeMatrix A B Q R Pstar 3 s = Pstar from fun s ↦ h (3 - s) s rfl
    intro d; induction d with
    | zero => intro s hs; exact rdeMatrix_of_le A B Q R Pstar (Nat.sub_eq_zero_iff_le.mp hs)
    | succ d ih =>
      intro s hs; rw [rdeMatrix_step A B Q R Pstar (by omega), ih (s + 1) (by omega), hdare]
  have hopt_gain : ∀ t, finiteOptGain A B Q R Pstar 3 t = Matrix.of ![![1 / 4, 1 / 2]] := fun t ↦ by
    rw [finiteOptGain_apply]; change Matrix.lqrGain A B R (Popt (t + 1)) = _; rw [hrde_all, hKstar]
  have hPtilde2 : Ptilde 2 = Matrix.of ![![51 / 50, 49 / 25], ![49 / 25, 127 / 25]] := by
    change rhpgLyap A B Q R Pstar 3 Ktilde 2 = _
    rw [rhpgLyap_step A B Q R Pstar (by omega : 2 < 3) Ktilde, rhpgLyap_self,
      Matrix.lyapunovStep_def, show Ktilde 2 = Matrix.of ![![7 / 20, 3 / 10]] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [A, B, Q, R, Pstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hopt1 : rhpgOptGain A B Q R Pstar 3 Ktilde 1 = Matrix.of ![![51 / 202, 49 / 101]] := by
    rw [rhpgOptGain_apply, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
      show rhpgLyap A B Q R Pstar 3 Ktilde (1 + 1) = Ptilde 2 from rfl, hPtilde2]
    have hS2 : R + Bᵀ * Matrix.of ![![(51 / 50 : ℝ), 49 / 25], ![49 / 25, 127 / 25]] * B =
        Matrix.of ![![101 / 50]] := by
      ext i j; fin_cases i; fin_cases j; simp [R, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hS2, inv_fin_one (by norm_num)]; ext i j; fin_cases i; fin_cases j <;>
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hδ1 : rhpgPolicyError A B Q R Pstar 3 Ktilde 1 = Matrix.of ![![-(1 / 404), 3 / 202]] := by
    rw [rhpgPolicyError_apply, hopt1]
    ext i j; fin_cases i; fin_cases j <;> (simp [Ktilde]; norm_num)
  have hPtilde1 : Ptilde 1 = Matrix.of ![![801 / 800, 797 / 400], ![797 / 400, 1009 / 200]] := by
    change rhpgLyap A B Q R Pstar 3 Ktilde 1 = _
    rw [rhpgLyap_step A B Q R Pstar (by omega : 1 < 3) Ktilde,
      show rhpgLyap A B Q R Pstar 3 Ktilde 2 = Ptilde 2 from rfl, hPtilde2,
      Matrix.lyapunovStep_def, show Ktilde 1 = Matrix.of ![![1 / 4, 1 / 2]] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [A, B, Q, R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hA_norm : ‖A‖ ≤ 1 / 2 := l2_opNorm_le_of_mulVec_sq A (by norm_num) fun x ↦ by
    simp [A, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hAK_norm : ∀ t, ‖A - B * finiteOptGain A B Q R Pstar 3 t‖ ≤ 3 / 4 := fun t ↦ by
    rw [hopt_gain t]; refine l2_opNorm_le_of_mulVec_sq _ (by norm_num) fun x ↦ ?_
    simp [A, B, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    nlinarith [sq_nonneg (x 0 + (1 / 4 : ℝ) * x 1), sq_nonneg (x 1)]
  have hdiff2_norm : ‖Popt 2 - Ptilde 2‖ ≤ 1 / 10 := by
    rw [hrde_all 2, hPtilde2]; refine l2_opNorm_le_of_mulVec_sq _ (by norm_num) fun x ↦ ?_
    simp [Pstar, dotProduct, Fin.sum_univ_two, Matrix.mulVec]; ring_nf
    nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hdiff1_ge : (9 / 200 : ℝ) ≤ ‖Popt 1 - Ptilde 1‖ := by
    have h11 : (Popt 1 - Ptilde 1) 1 1 = -(9 / 200) := by
      rw [hrde_all 1, hPtilde1]; simp [Pstar]; norm_num
    have hle := Matrix.norm_apply_le_l2_opNorm (Popt 1 - Ptilde 1) 1 1
    rwa [h11, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)] at hle
  have hδ1_norm : ‖rhpgPolicyError A B Q R Pstar 3 Ktilde 1‖ ≤ 1 / 50 := by
    rw [hδ1]; refine l2_opNorm_le_of_mulVec_sq _ (by norm_num) fun x ↦ ?_
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - 6 * x 1)]
  have hS2_norm : ‖Matrix.lqrControlHessian B R (Ptilde 2)‖ ≤ 3 := by
    rw [Matrix.lqrControlHessian_def, hPtilde2]
    refine l2_opNorm_le_of_mulVec_sq _ (by norm_num) fun x ↦ ?_
    simp [R, B, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mulVec]
    nlinarith [sq_nonneg (x 0)]
  refine ⟨hstab, hQ, hR, ⟨hPstar_psd, hdare,
      Matrix.isSchurStable_closedLoop_of_dare hQ hR hPstar_psd hdare⟩,
    by rw [sub_self]; exact Matrix.PosSemidef.zero, ?_⟩
  set φ := max (‖A - B * finiteOptGain A B Q R Pstar 3 0‖)
    (max (‖A - B * finiteOptGain A B Q R Pstar 3 1‖) ‖A - B * finiteOptGain A B Q R Pstar 3 2‖)
  have hφ_le : φ ≤ 3 / 4 := max_le (hAK_norm 0) (max_le (hAK_norm 1) (hAK_norm 2))
  have hφ_nn : 0 ≤ φ := le_max_of_le_left (norm_nonneg _)
  have h1 : φ * ‖A‖ * ‖Popt 2 - Ptilde 2‖ ≤ (3 / 4) * (1 / 2) * (1 / 10) := by gcongr
  have h2 : ‖rhpgPolicyError A B Q R Pstar 3 Ktilde 1‖ ^ 2 *
      ‖Matrix.lqrControlHessian B R (Ptilde 2)‖ ≤ (1 / 50 : ℝ) ^ 2 * 3 := by gcongr
  change φ * ‖A‖ * ‖Popt 2 - Ptilde 2‖ + ‖rhpgPolicyError A B Q R Pstar 3 Ktilde 1‖ ^ 2 *
    ‖Matrix.lqrControlHessian B R (Ptilde 2)‖ < ‖Popt 1 - Ptilde 1‖; linarith

/-- **Section 4 (`sim.tex`) scalar LQR benchmark**: for $A = (5)$, $B = (0.33)$, $Q = (1)$,
$R = (1)$, the unique stabilizing DARE solution $P^* = \mathrm{diag}(p) \succ 0$ solves
$1089 p^2 - 241089 p - 10000 = 0$, its optimal gain satisfies $|K^* - 14.5482| < 10^{-4}$, every
stabilizing gain $K \in \mathcal{K}$ satisfies $\frac{400}{33} < K_{0,0} < \frac{600}{33}$
($12.12\ldots < K_{0,0} < 18.18\ldots$), and the RHPG zero initialization $0 \notin \mathcal{K}$ is
unstable. -/
theorem sim_scalar_lqr_dare_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![5]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![33 / 100]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    ∃ Pstar : Matrix (Fin 1) (Fin 1) ℝ,
      Pstar.PosDef ∧
      Matrix.IsStabilizingDARE A B Q R Pstar ∧
      |(Matrix.lqrGain A B R Pstar) 0 0 - 145482 / 10000| < 1 / 10000 ∧
      (0 : Matrix (Fin 1) (Fin 1) ℝ) ∉ stabilizingPolicies A B ∧
      ∀ K : Matrix (Fin 1) (Fin 1) ℝ, K ∈ stabilizingPolicies A B →
        400 / 33 < K 0 0 ∧ K 0 0 < 600 / 33 := by
  dsimp only; set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![5]]
  set B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![33 / 100]]
  set Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  set R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]; set disc : ℝ := 58167465921
  have hsq : (√disc) ^ 2 = disc := Real.sq_sqrt (by dsimp [disc]; norm_num)
  have hdisc_lo : (241179323 / 1000 : ℝ) < √disc := by
    nlinarith [hsq, Real.sqrt_nonneg disc,
      show ((241179323 / 1000 : ℝ) ^ 2) < disc by dsimp [disc]; norm_num]
  have hdisc_hi : √disc < (241179324 / 1000 : ℝ) := by
    nlinarith [hsq, Real.sqrt_nonneg disc,
      show disc < ((241179324 / 1000 : ℝ) ^ 2) by dsimp [disc]; norm_num]
  set p : ℝ := (241089 + √disc) / 2178; have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp_quad : 1089 * p ^ 2 - 241089 * p - 10000 = 0 := by
    dsimp only [p]; ring_nf; rw [hsq]; dsimp [disc]; norm_num
  have hPstar_pos : (Matrix.of ![![p]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_fin_one hp_pos
  have hden_pos : 0 < 1 + (1089 / 10000 : ℝ) * p := by linarith
  have hS : R + Bᵀ * Matrix.of ![![p]] * B = Matrix.of ![![1 + (1089 / 10000) * p]] := by
    ext i j; fin_cases i; fin_cases j; simp [R, B, Matrix.mul_apply]; ring
  have hdare : Matrix.riccatiStep A B Q R (Matrix.of ![![p]]) = Matrix.of ![![p]] := by
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, hS, inv_fin_one hden_pos.ne']
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Q, Matrix.mul_apply]; field_simp [hden_pos.ne']; linarith [hp_quad]
  have hgain_val : (Matrix.lqrGain A B R (Matrix.of ![![p]])) 0 0 =
      ((33 / 20 : ℝ) * p) / (1 + (1089 / 10000 : ℝ) * p) := by
    rw [Matrix.lqrGain_def, Matrix.lqrControlHessian_def, hS, inv_fin_one hden_pos.ne']
    simp [A, B, Matrix.mul_apply]; ring
  have hgain_approx :
      |(Matrix.lqrGain A B R (Matrix.of ![![p]])) 0 0 - 145482 / 10000| < 1 / 10000 := by
    rw [hgain_val, abs_lt]
    have hp_lo : (482268323 / 2178000 : ℝ) < p := by dsimp only [p]; linarith
    have hp_hi : p < (482268324 / 2178000 : ℝ) := by dsimp only [p]; linarith
    exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hden_pos]; linarith,
      by rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos]; linarith⟩
  have hstab_bounds : ∀ K : Matrix (Fin 1) (Fin 1) ℝ, K ∈ stabilizingPolicies A B →
      400 / 33 < K 0 0 ∧ K 0 0 < 600 / 33 := fun K hK ↦ by
    rw [mem_stabilizingPolicies_iff, Matrix.isSchurStable_iff] at hK
    set c : ℝ := 5 - (33 / 100 : ℝ) * K 0 0
    have hpow : ∀ t : ℕ, ((A - B * K) ^ t) 0 0 = c ^ t := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
        simp [A, B, c, pow_succ, Matrix.vecMul, dotProduct]
    have htend : Tendsto (fun t : ℕ ↦ |c| ^ t) atTop (𝓝 0) := by
      simpa [← abs_pow, hpow] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hK 0) 0).abs
    have habs_lt : |c| < 1 := by
      by_contra hge; linarith [ge_of_tendsto' htend fun t ↦ one_le_pow₀ (not_lt.mp hge)]
    rw [abs_lt] at habs_lt; dsimp only [c] at habs_lt; constructor <;> linarith
  refine ⟨Matrix.of ![![p]], hPstar_pos, ⟨hPstar_pos.posSemidef, hdare,
      Matrix.isSchurStable_closedLoop_of_dare (posDef_fin_one (by norm_num))
        (posDef_fin_one (by norm_num)) hPstar_pos.posSemidef hdare⟩,
    hgain_approx, fun h0 ↦ by have hb := (hstab_bounds 0 h0).1; simp at hb; linarith, hstab_bounds⟩

end ErrataCounterexamplesAndSim

end Papers.arxiv_2302_13144
