module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Decentralized
   Constraint-Coupled Optimization with Inexact Oracle", arXiv:2309.06330,
   https://arxiv.org/abs/2309.06330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06330.DualAscent
public import PaperLib.LinearAlgebra.Matrix.SmallGain

import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# iDDGT Iterations, Averaging Identities (`average_z`), and Key LMI (`key_lemma`)

Formalizes the Inexact Decentralized Dual Gradient Tracking (`alg:iD2GT`, `id2gt_x`-`id2gt_l`),
coordinate equivalence (`iDDGT.tex:635-636`), exact average-tracking (`Lemma average_z`), the
4-component error vector `ζ^k` and linear matrix inequality `ζ^{k+1} ≤ M ζ^k + H ξ^k`
(`Lemma key_lemma`, `iDDGT.tex:697-732`), and two Case-1 counterexamples verifying the necessity
of `λ^*_c` and `‖x^0 - x^*(λ^0)‖ ≤ δ^0`.

## Main declarations

* `iddgtZUpdate`, `iddgtLamUpdate`, `IsIDDGTSeq`, `iddgtSeqZ`, `iddgtSeqLam`, `avgVec`,
  `average_z`, `avgLam_mem_colSpace`.
* `iddgtMatrix`, `iddgtInputMatrix`, `iddgtErrorVec`, `iddgtInexactVec`, `key_lemma_step`,
  `key_lemma`.
* `key_lemma_missing_init_error_counterexample`, `key_lemma_arbitrary_dual_opt_counterexample`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2309_06330

/-! ### 1. iDDGT Updates, Sequences, and `Lemma average_z` -/

section AlgorithmAndAverage

/-- Stacked gradient-tracking update `z^{k+1} = (W ⊗ I_p) z^k + boldA (x^{k+1} - x^k)`
(`iDDGT.tex:648`). -/
def iddgtZUpdate {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (zk : StackedZ n p) (xk xnext : StackedX d) : StackedZ n p :=
  Matrix.kronIdMap W zk + blockDiagCLM A (xnext - xk)

theorem iddgtZUpdate_def {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (zk : StackedZ n p) (xk xnext : StackedX d) :
    iddgtZUpdate W A zk xk xnext = Matrix.kronIdMap W zk + blockDiagCLM A (xnext - xk) := by
  unfold iddgtZUpdate; rfl

/-- Per-agent coordinate form of `iddgtZUpdate` matching `Alg. 1` line `635`. -/
theorem iddgtZUpdate_apply {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (zk : StackedZ n p) (xk xnext : StackedX d) (i : Fin n) :
    iddgtZUpdate W A zk xk xnext i =
      (∑ j : Fin n, W i j • zk j) + localCLM A i (xnext i - xk i) := by
  rw [iddgtZUpdate_def, PiLp.add_apply, Matrix.kronIdMap_apply, blockDiagCLM_apply,
    PiLp.sub_apply]

/-- Stacked dual update `λ^{k+1} = (W ⊗ I_p)(λ^k + β z^{k+1})` (`iDDGT.tex:649`). -/
def iddgtLamUpdate {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (lamk znext : StackedZ n p) : StackedZ n p :=
  Matrix.kronIdMap W (lamk + β • znext)

theorem iddgtLamUpdate_def {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (lamk znext : StackedZ n p) :
    iddgtLamUpdate W β lamk znext = Matrix.kronIdMap W (lamk + β • znext) := by
  unfold iddgtLamUpdate; rfl

/-- Per-agent coordinate form of `iddgtLamUpdate` matching `Alg. 1` line `636`. -/
theorem iddgtLamUpdate_apply {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (lamk znext : StackedZ n p) (i : Fin n) :
    iddgtLamUpdate W β lamk znext i =
      ∑ j : Fin n, W i j • (lamk j + β • znext j) := by
  rw [iddgtLamUpdate_def, Matrix.kronIdMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.add_apply, PiLp.smul_apply]

/-- Predicate characterizing an iDDGT iterate triple `(x, z, λ)` (`Alg. 1` / `Eq. id2gt`). -/
structure IsIDDGTSeq {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (β : ℝ)
    (x : ℕ → StackedX d) (z lam : ℕ → StackedZ n p) : Prop where
  init_z : ∀ i : Fin n, z 0 i = localCLM A i (x 0 i) - (n : ℝ)⁻¹ • b
  step_z : ∀ k : ℕ, z (k + 1) = iddgtZUpdate W A (z k) (x k) (x (k + 1))
  step_lam : ∀ k : ℕ, lam (k + 1) = iddgtLamUpdate W β (lam k) (z (k + 1))

/-- Recursive construction of the iDDGT gradient-tracking sequence `z^k` from `x`. -/
def iddgtSeqZ {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (x : ℕ → StackedX d) : ℕ → StackedZ n p
  | 0 => WithLp.toLp 2 fun i : Fin n ↦ localCLM A i (x 0 i) - (n : ℝ)⁻¹ • b
  | k + 1 => iddgtZUpdate W A (iddgtSeqZ W A b x k) (x k) (x (k + 1))

@[simp]
theorem iddgtSeqZ_zero {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (x : ℕ → StackedX d) (i : Fin n) :
    iddgtSeqZ W A b x 0 i = localCLM A i (x 0 i) - (n : ℝ)⁻¹ • b := by
  conv_lhs => unfold iddgtSeqZ

@[simp]
theorem iddgtSeqZ_succ {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (x : ℕ → StackedX d) (k : ℕ) :
    iddgtSeqZ W A b x (k + 1) =
      iddgtZUpdate W A (iddgtSeqZ W A b x k) (x k) (x (k + 1)) := by
  conv_lhs => unfold iddgtSeqZ

/-- Recursive construction of the iDDGT dual sequence `λ^k` from `x` and `λ^0`. -/
def iddgtSeqLam {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (β : ℝ) (x : ℕ → StackedX d) (lam0 : StackedZ n p) :
    ℕ → StackedZ n p
  | 0 => lam0
  | k + 1 => iddgtLamUpdate W β (iddgtSeqLam W A b β x lam0 k) (iddgtSeqZ W A b x (k + 1))

@[simp]
theorem iddgtSeqLam_zero {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (β : ℝ) (x : ℕ → StackedX d) (lam0 : StackedZ n p) :
    iddgtSeqLam W A b β x lam0 0 = lam0 := by
  conv_lhs => unfold iddgtSeqLam

@[simp]
theorem iddgtSeqLam_succ {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (β : ℝ) (x : ℕ → StackedX d) (lam0 : StackedZ n p) (k : ℕ) :
    iddgtSeqLam W A b β x lam0 (k + 1) =
      iddgtLamUpdate W β (iddgtSeqLam W A b β x lam0 k) (iddgtSeqZ W A b x (k + 1)) := by
  conv_lhs => unfold iddgtSeqLam

theorem iddgtSeq_isIDDGTSeq {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (β : ℝ) (x : ℕ → StackedX d) (lam0 : StackedZ n p) :
    IsIDDGTSeq W A b β x (iddgtSeqZ W A b x) (iddgtSeqLam W A b β x lam0) :=
  ⟨fun i ↦ iddgtSeqZ_zero W A b x i,
   fun k ↦ iddgtSeqZ_succ W A b x k,
   fun k ↦ iddgtSeqLam_succ W A b β x lam0 k⟩

/-- Agent average `(1 / n) ∑ i, u_i` of a stacked vector `u : StackedZ n p` (`iDDGT.tex:685`). -/
def avgVec {n p : ℕ} (u : StackedZ n p) : EuclideanSpace ℝ (Fin p) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, u i

theorem avgVec_def {n p : ℕ} (u : StackedZ n p) :
    avgVec u = (n : ℝ)⁻¹ • ∑ i : Fin n, u i := by
  unfold avgVec; rfl

theorem replicateZ_avgVec {n p : ℕ} (u : StackedZ n p) :
    replicateZ n (avgVec u) = Matrix.kronIdMap (Matrix.completeConsensus (Fin n)) u := by
  ext i k
  rw [replicateZ_apply, avgVec_def, Matrix.kronIdMap_completeConsensus_apply, Fintype.card_fin]

theorem avgVec_add {n p : ℕ} (u v : StackedZ n p) :
    avgVec (u + v) = avgVec u + avgVec v := by
  simp only [avgVec_def, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

theorem avgVec_smul {n p : ℕ} (c : ℝ) (u : StackedZ n p) :
    avgVec (c • u) = c • avgVec u := by
  simp only [avgVec_def, PiLp.smul_apply, ← Finset.smul_sum, smul_comm c]

theorem avgVec_kronIdMap {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsBalancedConsensus) (u : StackedZ n p) :
    avgVec (Matrix.kronIdMap W u) = avgVec u := by
  rw [avgVec_def, avgVec_def]
  congr 1
  simp_rw [Matrix.kronIdMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, (Matrix.isBalancedConsensus_iff_sum.mp hW).2 j, one_smul]

theorem avgVec_blockDiagCLM {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (x : StackedX d) :
    avgVec (blockDiagCLM A x) = (n : ℝ)⁻¹ • globalCouplingCLM A x := by
  rw [avgVec_def, sum_blockDiagCLM_apply]

/-- **Lemma `average_z`** (`iDDGT.tex:688-695`, proof `988-1000`):
Under column/double stochasticity of `W` and `z_i^0 = A_i x_i^0 - (1/n) b`, the network averages
exactly track the global constraint residual:
`avg(z^k) = (1/n)(A x^k - b)`, `avg(z^{k+1}) = avg(z^k) + (1/n) A (x^{k+1} - x^k)`, and
`avg(λ^{k+1}) = avg(λ^k) + β avg(z^{k+1}) = avg(λ^k) + (β/n)(A x^{k+1} - b)`. -/
theorem average_z {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsBalancedConsensus)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin p)} {β : ℝ}
    {x : ℕ → StackedX d} {z lam : ℕ → StackedZ n p}
    (hseq : IsIDDGTSeq W A b β x z lam) :
    (∀ k : ℕ, avgVec (z k) = (n : ℝ)⁻¹ • (globalCouplingCLM A (x k) - b)) ∧
      (∀ k : ℕ, avgVec (z (k + 1)) =
        avgVec (z k) + (n : ℝ)⁻¹ • globalCouplingCLM A (x (k + 1) - x k)) ∧
      (∀ k : ℕ, avgVec (lam (k + 1)) = avgVec (lam k) + β • avgVec (z (k + 1))) ∧
      (∀ k : ℕ, avgVec (lam (k + 1)) =
        avgVec (lam k) + (β / n) • (globalCouplingCLM A (x (k + 1)) - b)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hz_step : ∀ k : ℕ, avgVec (z (k + 1)) =
      avgVec (z k) + (n : ℝ)⁻¹ • globalCouplingCLM A (x (k + 1) - x k) := fun k ↦ by
    rw [hseq.step_z k, iddgtZUpdate_def, avgVec_add, avgVec_kronIdMap hW, avgVec_blockDiagCLM]
  have hz_eq : ∀ k : ℕ, avgVec (z k) = (n : ℝ)⁻¹ • (globalCouplingCLM A (x k) - b) := fun k ↦ by
    induction k with
    | zero =>
      rw [avgVec_def]
      simp_rw [hseq.init_z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul,
        ← globalCouplingCLM_apply]
    | succ k ih =>
      rw [hz_step k, ih, map_sub, ← smul_add]
      congr 1
      abel
  have hlam_step : ∀ k : ℕ, avgVec (lam (k + 1)) = avgVec (lam k) + β • avgVec (z (k + 1)) :=
    fun k ↦ by
      rw [hseq.step_lam k, iddgtLamUpdate_def, avgVec_kronIdMap hW, avgVec_add, avgVec_smul]
  have hlam_res : ∀ k : ℕ, avgVec (lam (k + 1)) =
      avgVec (lam k) + (β / n) • (globalCouplingCLM A (x (k + 1)) - b) := fun k ↦ by
    rw [hlam_step k, hz_eq (k + 1), smul_smul, div_eq_mul_inv]
  exact ⟨hz_eq, hz_step, hlam_step, hlam_res⟩

theorem avgLam_mem_colSpace {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsBalancedConsensus)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin p)} (hfeas : IsCoupledProblemFeasible A b)
    {β : ℝ} {x : ℕ → StackedX d} {z lam : ℕ → StackedZ n p}
    (hseq : IsIDDGTSeq W A b β x z lam) (hlam0 : avgVec (lam 0) ∈ colSpace A) (k : ℕ) :
    avgVec (lam k) ∈ colSpace A := by
  obtain ⟨xFeas, hxFeas⟩ := (isCoupledProblemFeasible_def A b).mp hfeas
  induction k with
  | zero => exact hlam0
  | succ k ih =>
    rw [(average_z hW hseq).2.2.2 k]
    refine (colSpace A).add_mem ih ((colSpace A).smul_mem (β / n) ?_)
    refine (mem_colSpace_iff A _).mpr ⟨x (k + 1) - xFeas, ?_⟩
    rw [map_sub, hxFeas]

end AlgorithmAndAverage

/-! ### 2. Error System `(M, H, ζ^k, ξ^k)` and `Lemma key_lemma` -/

section KeyLMI

/-- Previous-iterate dual vector `λ^{k-1}` with `λ^{-1} := λ^0`. -/
def lamPrev {n p : ℕ} (lam : ℕ → StackedZ n p) : ℕ → StackedZ n p
  | 0 => lam 0
  | k + 1 => lam k

@[simp]
theorem lamPrev_zero {n p : ℕ} (lam : ℕ → StackedZ n p) : lamPrev lam 0 = lam 0 := by
  unfold lamPrev; rfl

@[simp]
theorem lamPrev_succ {n p : ℕ} (lam : ℕ → StackedZ n p) (k : ℕ) :
    lamPrev lam (k + 1) = lam k := by
  unfold lamPrev; rfl

/-- The `4`-dimensional error vector `ζ^k` in `Lemma key_lemma` (`iDDGT.tex:707-712`), using the
unique column-space dual optimum `λ^*_c = dualOptCol f A b`. -/
def iddgtErrorVec {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (z lam : ℕ → StackedZ n p) (k : ℕ) : Fin 4 → ℝ
  | 0 => ‖z k - replicateZ n (avgVec (z k))‖
  | 1 => ‖lam k - replicateZ n (avgVec (lam k))‖
  | 2 => ‖lam k - lamPrev lam k‖
  | 3 => Real.sqrt n * ‖avgVec (lam k) - dualOptCol f A b‖

theorem iddgtErrorVec_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (z lam : ℕ → StackedZ n p) (k : ℕ) :
    iddgtErrorVec f A b z lam k = ![
      ‖z k - replicateZ n (avgVec (z k))‖,
      ‖lam k - replicateZ n (avgVec (lam k))‖,
      ‖lam k - lamPrev lam k‖,
      Real.sqrt n * ‖avgVec (lam k) - dualOptCol f A b‖] := by
  ext i; fin_cases i <;> rfl

theorem iddgtErrorVec_nonneg {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (z lam : ℕ → StackedZ n p) (k : ℕ) (i : Fin 4) :
    0 ≤ iddgtErrorVec f A b z lam k i := by
  fin_cases i <;> dsimp [iddgtErrorVec] <;> positivity

/-- The `2`-dimensional oracle-inexactness vector `ξ^k = [δ^{k+1}, δ^k]^⊤` (`iDDGT.tex:712`). -/
def iddgtInexactVec (δ : ℕ → ℝ) (k : ℕ) : Fin 2 → ℝ
  | 0 => δ (k + 1)
  | 1 => δ k

theorem iddgtInexactVec_def (δ : ℕ → ℝ) (k : ℕ) :
    iddgtInexactVec δ k = ![δ (k + 1), δ k] := by
  ext i; fin_cases i <;> rfl

theorem iddgtInexactVec_zero (δ : ℕ → ℝ) (k : ℕ) :
    iddgtInexactVec δ k 0 = δ (k + 1) := by
  unfold iddgtInexactVec; rfl

theorem iddgtInexactVec_one (δ : ℕ → ℝ) (k : ℕ) :
    iddgtInexactVec δ k 1 = δ k := by
  unfold iddgtInexactVec; rfl

/-- The `4 × 4` nonnegative gain matrix `M` (`iDDGT.tex:714-719`). -/
def iddgtMatrix {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let σ := consensusCoeff W
  let sA := sigmaMaxA A
  let sbA := sigmaMaxBoldA A
  let μm := muMin μ
  let ν := dualAscentRate A μ l (β / n)
  Matrix.of ![
    ![σ, 0, sbA ^ 2 / μm, 0],
    ![β * σ ^ 2, σ, β * σ * sbA ^ 2 / μm, 0],
    ![β * σ, 1 + σ + β * sA * sbA / (Real.sqrt n * μm), β * sbA ^ 2 / μm,
      β * sA ^ 2 / (n * μm)],
    ![0, β * sA * sbA / (Real.sqrt n * μm), 0, ν]]

theorem iddgtMatrix_def {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) :
    iddgtMatrix W A μ l β =
      let σ := consensusCoeff W
      let sA := sigmaMaxA A
      let sbA := sigmaMaxBoldA A
      let μm := muMin μ
      let ν := dualAscentRate A μ l (β / n)
      Matrix.of ![
        ![σ, 0, sbA ^ 2 / μm, 0],
        ![β * σ ^ 2, σ, β * σ * sbA ^ 2 / μm, 0],
        ![β * σ, 1 + σ + β * sA * sbA / (Real.sqrt n * μm), β * sbA ^ 2 / μm,
          β * sA ^ 2 / (n * μm)],
        ![0, β * sA * sbA / (Real.sqrt n * μm), 0, ν]] := by
  unfold iddgtMatrix; rfl

theorem iddgtMatrix_mulVec_zero {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) (v : Fin 4 → ℝ) :
    (iddgtMatrix W A μ l β *ᵥ v) 0 =
      consensusCoeff W * v 0 + (sigmaMaxBoldA A ^ 2 / muMin μ) * v 2 := by
  rw [iddgtMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  change consensusCoeff W * v 0 + 0 * v 1 + (sigmaMaxBoldA A ^ 2 / muMin μ) * v 2 + 0 * v 3 = _
  ring

theorem iddgtMatrix_mulVec_one {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) (v : Fin 4 → ℝ) :
    (iddgtMatrix W A μ l β *ᵥ v) 1 =
      β * consensusCoeff W ^ 2 * v 0 + consensusCoeff W * v 1 +
        (β * consensusCoeff W * sigmaMaxBoldA A ^ 2 / muMin μ) * v 2 := by
  rw [iddgtMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  change β * consensusCoeff W ^ 2 * v 0 + consensusCoeff W * v 1 +
      (β * consensusCoeff W * sigmaMaxBoldA A ^ 2 / muMin μ) * v 2 + 0 * v 3 = _
  ring

theorem iddgtMatrix_mulVec_two {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) (v : Fin 4 → ℝ) :
    (iddgtMatrix W A μ l β *ᵥ v) 2 =
      β * consensusCoeff W * v 0 +
        (1 + consensusCoeff W + β * sigmaMaxA A * sigmaMaxBoldA A / (Real.sqrt n * muMin μ)) *
          v 1 +
        (β * sigmaMaxBoldA A ^ 2 / muMin μ) * v 2 +
        (β * sigmaMaxA A ^ 2 / (n * muMin μ)) * v 3 := by
  rw [iddgtMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  change β * consensusCoeff W * v 0 +
      (1 + consensusCoeff W + β * sigmaMaxA A * sigmaMaxBoldA A / (Real.sqrt n * muMin μ)) *
        v 1 +
      (β * sigmaMaxBoldA A ^ 2 / muMin μ) * v 2 +
      (β * sigmaMaxA A ^ 2 / (n * muMin μ)) * v 3 = _
  ring

theorem iddgtMatrix_mulVec_three {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (μ l : Fin n → ℝ) (β : ℝ) (v : Fin 4 → ℝ) :
    (iddgtMatrix W A μ l β *ᵥ v) 3 =
      (β * sigmaMaxA A * sigmaMaxBoldA A / (Real.sqrt n * muMin μ)) * v 1 +
        dualAscentRate A μ l (β / n) * v 3 := by
  rw [iddgtMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  change 0 * v 0 + (β * sigmaMaxA A * sigmaMaxBoldA A / (Real.sqrt n * muMin μ)) * v 1 +
      0 * v 2 + dualAscentRate A μ l (β / n) * v 3 = _
  ring

/-- The `4 × 2` nonnegative oracle-inexactness matrix `H` (`iDDGT.tex:724-729`). -/
def iddgtInputMatrix {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (β : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  let σ := consensusCoeff W
  let sA := sigmaMaxA A
  let sbA := sigmaMaxBoldA A
  Matrix.of ![
    ![sbA, sbA],
    ![β * σ * sbA, β * σ * sbA],
    ![β * (sbA + sA / Real.sqrt n), β * sbA],
    ![β * sA / Real.sqrt n, 0]]

theorem iddgtInputMatrix_def {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (β : ℝ) :
    iddgtInputMatrix W A β =
      let σ := consensusCoeff W
      let sA := sigmaMaxA A
      let sbA := sigmaMaxBoldA A
      Matrix.of ![
        ![sbA, sbA],
        ![β * σ * sbA, β * σ * sbA],
        ![β * (sbA + sA / Real.sqrt n), β * sbA],
        ![β * sA / Real.sqrt n, 0]] := by
  unfold iddgtInputMatrix; rfl

theorem iddgtInputMatrix_mulVec_zero {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (β : ℝ) (u : Fin 2 → ℝ) :
    (iddgtInputMatrix W A β *ᵥ u) 0 = sigmaMaxBoldA A * u 0 + sigmaMaxBoldA A * u 1 := by
  rw [iddgtInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change sigmaMaxBoldA A * u 0 + sigmaMaxBoldA A * u 1 = _
  rfl

theorem iddgtInputMatrix_mulVec_one {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (β : ℝ) (u : Fin 2 → ℝ) :
    (iddgtInputMatrix W A β *ᵥ u) 1 =
      β * consensusCoeff W * sigmaMaxBoldA A * u 0 +
        β * consensusCoeff W * sigmaMaxBoldA A * u 1 := by
  rw [iddgtInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change β * consensusCoeff W * sigmaMaxBoldA A * u 0 +
      β * consensusCoeff W * sigmaMaxBoldA A * u 1 = _
  ring

theorem iddgtInputMatrix_mulVec_two {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (β : ℝ) (u : Fin 2 → ℝ) :
    (iddgtInputMatrix W A β *ᵥ u) 2 =
      β * (sigmaMaxBoldA A + sigmaMaxA A / Real.sqrt n) * u 0 +
        β * sigmaMaxBoldA A * u 1 := by
  rw [iddgtInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change β * (sigmaMaxBoldA A + sigmaMaxA A / Real.sqrt n) * u 0 +
      β * sigmaMaxBoldA A * u 1 = _
  ring

theorem iddgtInputMatrix_mulVec_three {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (β : ℝ) (u : Fin 2 → ℝ) :
    (iddgtInputMatrix W A β *ᵥ u) 3 = (β * sigmaMaxA A / Real.sqrt n) * u 0 := by
  rw [iddgtInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (β * sigmaMaxA A / Real.sqrt n) * u 0 + 0 * u 1 = _
  ring

theorem iddgtMatrix_nonneg {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    Matrix.IsEntrywiseNonneg (iddgtMatrix W A μ l β) := by
  have hμm : 0 < muMin μ := muMin_pos h
  have hσ : 0 ≤ consensusCoeff W := consensusCoeff_nonneg W
  have hsA : 0 ≤ sigmaMaxA A := sigmaMaxA_nonneg A
  have hsbA : 0 ≤ sigmaMaxBoldA A := sigmaMaxBoldA_nonneg A
  have hν : 0 ≤ dualAscentRate A μ l (β / n) := by
    rw [dualAscentRate_def]; exact le_max_of_le_left (abs_nonneg _)
  intro i j
  rw [iddgtMatrix_def]
  fin_cases i <;> fin_cases j
  · exact hσ
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) hμm.le
  · exact le_rfl
  · exact mul_nonneg hβ (sq_nonneg _)
  · exact hσ
  · exact div_nonneg (mul_nonneg (mul_nonneg hβ hσ) (sq_nonneg _)) hμm.le
  · exact le_rfl
  · exact mul_nonneg hβ hσ
  · exact add_nonneg (add_nonneg zero_le_one hσ)
      (div_nonneg (mul_nonneg (mul_nonneg hβ hsA) hsbA) (mul_nonneg (Real.sqrt_nonneg _) hμm.le))
  · exact div_nonneg (mul_nonneg hβ (sq_nonneg _)) hμm.le
  · exact div_nonneg (mul_nonneg hβ (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hμm.le)
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (mul_nonneg hβ hsA) hsbA) (mul_nonneg (Real.sqrt_nonneg _) hμm.le)
  · exact le_rfl
  · exact hν

theorem iddgtInputMatrix_nonneg {n p : ℕ} {d : Fin n → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∀ i : Fin 4, ∀ j : Fin 2, 0 ≤ iddgtInputMatrix W A β i j := by
  have hσ : 0 ≤ consensusCoeff W := consensusCoeff_nonneg W
  have hsA : 0 ≤ sigmaMaxA A := sigmaMaxA_nonneg A
  have hsbA : 0 ≤ sigmaMaxBoldA A := sigmaMaxBoldA_nonneg A
  intro i j
  rw [iddgtInputMatrix_def]
  fin_cases i <;> fin_cases j
  · exact hsbA
  · exact hsbA
  · exact mul_nonneg (mul_nonneg hβ hσ) hsbA
  · exact mul_nonneg (mul_nonneg hβ hσ) hsbA
  · exact mul_nonneg hβ (add_nonneg hsbA (div_nonneg hsA (Real.sqrt_nonneg _)))
  · exact mul_nonneg hβ hsbA
  · exact div_nonneg (mul_nonneg hβ hsA) (Real.sqrt_nonneg _)
  · exact le_rfl

private lemma mulVec_mono_nonneg {ι κ : Type*} [Fintype κ] {M : Matrix ι κ ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u v : κ → ℝ} (huv : ∀ j, u j ≤ v j) (i : ι) :
    (M *ᵥ u) i ≤ (M *ᵥ v) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hM i j)

private lemma mulVec_add_mul_smul_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : Matrix.IsEntrywiseNonneg M) {v w : ι → ℝ} (hvw : ∀ i, v i ≤ w i) (i : ι) :
    (M *ᵥ v) i ≤ (M *ᵥ w) i :=
  mulVec_mono_nonneg (fun a b ↦ hM a b) hvw i

/-- One-step linear matrix inequality `ζ^{k+1} ≤ M ζ^k + H ξ^k` (`iDDGT.tex:1104`). -/
theorem key_lemma_step {n p : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin p)} (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < 2 * n * muMin μ / sigmaMaxA A ^ 2)
    {x : ℕ → StackedX d} {z lam : ℕ → StackedZ n p} {δ : ℕ → ℝ}
    (hseq : IsIDDGTSeq W A b β x z lam) (hlam0 : lam 0 = 0)
    (herr0 : ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ 0)
    (herr : ∀ m : ℕ, ‖x (m + 1) - primalFullOpt f A (lam m)‖ ≤ δ (m + 1)) (k : ℕ) :
    ∀ i : Fin 4,
      iddgtErrorVec f A b z lam (k + 1) i ≤
        (iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam k) i +
          (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ k) i := by
  let σ := consensusCoeff W
  let sA := sigmaMaxA A
  let sbA := sigmaMaxBoldA A
  let μm := muMin μ
  let ν := dualAscentRate A μ l (β / n)
  let M := iddgtMatrix W A μ l β
  let H := iddgtInputMatrix W A β
  let ζ := iddgtErrorVec f A b z lam
  let ξ := iddgtInexactVec δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hμm_pos : 0 < μm := muMin_pos h
  have hbal : W.IsBalancedConsensus :=
    Matrix.IsBalancedConsensus.of_mem_doublyStochastic ((isValidMixingMatrix_def W).mp hW).2.1
  have havg := average_z hbal hseq
  have herr_prev : ‖x k - primalFullOpt f A (lamPrev lam k)‖ ≤ δ k := by
    cases k with
    | zero => simpa using herr0
    | succ m => exact herr m
  have hdx : ‖x (k + 1) - x k‖ ≤
      (sbA / μm) * ζ k 2 + δ (k + 1) + δ k := by
    have hsplit : x (k + 1) - x k =
        (x (k + 1) - primalFullOpt f A (lam k)) +
          (primalFullOpt f A (lam k) - primalFullOpt f A (lamPrev lam k)) +
          (primalFullOpt f A (lamPrev lam k) - x k) := by abel
    have htri : ‖x (k + 1) - x k‖ ≤
        ‖x (k + 1) - primalFullOpt f A (lam k)‖ +
          ‖primalFullOpt f A (lam k) - primalFullOpt f A (lamPrev lam k)‖ +
          ‖primalFullOpt f A (lamPrev lam k) - x k‖ := by
      rw [hsplit]
      calc ‖(x (k + 1) - primalFullOpt f A (lam k)) +
            (primalFullOpt f A (lam k) - primalFullOpt f A (lamPrev lam k)) +
            (primalFullOpt f A (lamPrev lam k) - x k)‖
          ≤ ‖(x (k + 1) - primalFullOpt f A (lam k)) +
              (primalFullOpt f A (lam k) - primalFullOpt f A (lamPrev lam k))‖ +
            ‖primalFullOpt f A (lamPrev lam k) - x k‖ := norm_add_le _ _
        _ ≤ ‖x (k + 1) - primalFullOpt f A (lam k)‖ +
              ‖primalFullOpt f A (lam k) - primalFullOpt f A (lamPrev lam k)‖ +
            ‖primalFullOpt f A (lamPrev lam k) - x k‖ := by
            gcongr; exact norm_add_le _ _
    have hlip := primalFullOpt_lipschitz h A (lam k) (lamPrev lam k)
    have hprev' : ‖primalFullOpt f A (lamPrev lam k) - x k‖ ≤ δ k := by
      rwa [norm_sub_rev]
    change ‖x (k + 1) - x k‖ ≤ (sbA / μm) * ‖lam k - lamPrev lam k‖ + δ (k + 1) + δ k
    linarith [herr k]
  have hz_step_bd : ζ (k + 1) 0 ≤
      σ * ζ k 0 + (sbA ^ 2 / μm) * ζ k 2 + sbA * (δ (k + 1) + δ k) := by
    change ‖z (k + 1) - replicateZ n (avgVec (z (k + 1)))‖ ≤ _
    have hident : z (k + 1) - replicateZ n (avgVec (z (k + 1))) =
        (Matrix.kronIdMap W (z k) - replicateZ n (avgVec (z k))) +
        (blockDiagCLM A (x (k + 1) - x k) -
          WithLp.toLp 2 (fun _ : Fin n ↦
            (n : ℝ)⁻¹ • ∑ i : Fin n, blockDiagCLM A (x (k + 1) - x k) i)) := by
      rw [havg.2.1 k, hseq.step_z k, iddgtZUpdate_def, replicateZ_add, sum_blockDiagCLM_apply]
      ext i m
      simp [replicateZ_apply, PiLp.add_apply, PiLp.sub_apply]
      ring
    have hcons := consensus_lifted hW (z k)
    dsimp only at hcons
    rw [← replicateZ_avgVec] at hcons
    have havgb := average_vec (blockDiagCLM A (x (k + 1) - x k))
    have hdiag := norm_blockDiagCLM_le A (x (k + 1) - x k)
    have htri : ‖z (k + 1) - replicateZ n (avgVec (z (k + 1)))‖ ≤
        σ * ζ k 0 + sbA * ‖x (k + 1) - x k‖ := by
      rw [hident]
      exact (norm_add_le _ _).trans (add_le_add hcons (havgb.trans hdiag))
    have hmul := mul_le_mul_of_nonneg_left hdx (sigmaMaxBoldA_nonneg A)
    calc ‖z (k + 1) - replicateZ n (avgVec (z (k + 1)))‖
        ≤ σ * ζ k 0 + sbA * ‖x (k + 1) - x k‖ := htri
      _ ≤ σ * ζ k 0 + sbA * ((sbA / μm) * ζ k 2 + δ (k + 1) + δ k) := by linarith
      _ = σ * ζ k 0 + (sbA ^ 2 / μm) * ζ k 2 + sbA * (δ (k + 1) + δ k) := by ring
  have hlam_cons_bd : ζ (k + 1) 1 ≤
      β * σ ^ 2 * ζ k 0 + σ * ζ k 1 + (β * σ * sbA ^ 2 / μm) * ζ k 2 +
        β * σ * sbA * (δ (k + 1) + δ k) := by
    change ‖lam (k + 1) - replicateZ n (avgVec (lam (k + 1)))‖ ≤ _
    have hident : lam (k + 1) - replicateZ n (avgVec (lam (k + 1))) =
        (Matrix.kronIdMap W (lam k) - replicateZ n (avgVec (lam k))) +
        β • (Matrix.kronIdMap W (z (k + 1)) - replicateZ n (avgVec (z (k + 1)))) := by
      rw [havg.2.2.1 k, hseq.step_lam k, iddgtLamUpdate_def, map_add, map_smul, replicateZ_add,
        replicateZ_smul, smul_sub]
      abel
    have hcons_lam := consensus_lifted hW (lam k)
    dsimp only at hcons_lam
    rw [← replicateZ_avgVec] at hcons_lam
    have hcons_z := consensus_lifted hW (z (k + 1))
    dsimp only at hcons_z
    rw [← replicateZ_avgVec] at hcons_z
    have htri : ‖lam (k + 1) - replicateZ n (avgVec (lam (k + 1)))‖ ≤
        σ * ζ k 1 + β * σ * ζ (k + 1) 0 := by
      rw [hident]
      have hsm : ‖β • (Matrix.kronIdMap W (z (k + 1)) - replicateZ n (avgVec (z (k + 1))))‖ ≤
          β * σ * ζ (k + 1) 0 := by
        rw [norm_smul, Real.norm_of_nonneg hβ0.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left hcons_z hβ0.le
      exact (norm_add_le _ _).trans (add_le_add hcons_lam hsm)
    have hmul := mul_le_mul_of_nonneg_left hz_step_bd
      (mul_nonneg hβ0.le (consensusCoeff_nonneg W))
    calc ‖lam (k + 1) - replicateZ n (avgVec (lam (k + 1)))‖
        ≤ σ * ζ k 1 + β * σ * ζ (k + 1) 0 := htri
      _ ≤ σ * ζ k 1 + (β * σ) *
          (σ * ζ k 0 + (sbA ^ 2 / μm) * ζ k 2 + sbA * (δ (k + 1) + δ k)) := by
          linarith
      _ = β * σ ^ 2 * ζ k 0 + σ * ζ k 1 + (β * σ * sbA ^ 2 / μm) * ζ k 2 +
          β * σ * sbA * (δ (k + 1) + δ k) := by ring
  have hz_full_bd : ‖z (k + 1)‖ ≤
      σ * ζ k 0 + (sA * sbA / (Real.sqrt n * μm)) * ζ k 1 + (sbA ^ 2 / μm) * ζ k 2 +
        (sA ^ 2 / (n * μm)) * ζ k 3 + (sbA + sA / Real.sqrt n) * δ (k + 1) + sbA * δ k := by
    have hx_opt_feas : globalCouplingCLM A (primalOpt f A b) = b :=
      primalOpt_feasible h A b hA hfeas
    have hsplit : z (k + 1) =
        (z (k + 1) - replicateZ n (avgVec (z (k + 1)))) +
        replicateZ n (avgVec (z (k + 1)) -
          (n : ℝ)⁻¹ • (globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k))) - b)) +
        replicateZ n ((n : ℝ)⁻¹ •
          globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k)) - primalOpt f A b)) := by
      ext i m
      simp [replicateZ_apply, PiLp.add_apply, PiLp.sub_apply, map_sub, hx_opt_feas]
    have hterm2 : ‖replicateZ n (avgVec (z (k + 1)) -
        (n : ℝ)⁻¹ • (globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k))) - b))‖ ≤
        (sA / Real.sqrt n) * δ (k + 1) + (sA * sbA / (Real.sqrt n * μm)) * ζ k 1 := by
      rw [havg.1 (k + 1), norm_replicateZ, ← smul_sub]
      have hdiff_sub : (globalCouplingCLM A (x (k + 1)) - b) -
          (globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k))) - b) =
          globalCouplingCLM A (x (k + 1) - primalOptOfLam f A (avgVec (lam k))) := by
        rw [map_sub]; abel
      rw [hdiff_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hcoef : Real.sqrt n * (n : ℝ)⁻¹ = 1 / Real.sqrt n := by
        field_simp [hsqrtn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]
      rw [← mul_assoc, hcoef]
      have hprimal : ‖x (k + 1) - primalOptOfLam f A (avgVec (lam k))‖ ≤
          δ (k + 1) + (sbA / μm) * ζ k 1 := by
        have htri := norm_add_le (x (k + 1) - primalFullOpt f A (lam k))
          (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k)))
        rw [sub_add_sub_cancel] at htri
        have hlip := primalFullOpt_lipschitz h A (lam k) (replicateZ n (avgVec (lam k)))
        rw [← primalOptOfLam_def] at hlip
        exact htri.trans (add_le_add (herr k) hlip)
      have hA_bd := (norm_globalCouplingCLM_le A _).trans
        (mul_le_mul_of_nonneg_left hprimal (sigmaMaxA_nonneg A))
      calc (1 / Real.sqrt n) * ‖globalCouplingCLM A
            (x (k + 1) - primalOptOfLam f A (avgVec (lam k)))‖
          ≤ (1 / Real.sqrt n) * (sA * (δ (k + 1) + (sbA / μm) * ζ k 1)) := by
            exact mul_le_mul_of_nonneg_left hA_bd (by positivity)
        _ = (sA / Real.sqrt n) * δ (k + 1) + (sA * sbA / (Real.sqrt n * μm)) * ζ k 1 := by
            ring
    have hterm3 : ‖replicateZ n ((n : ℝ)⁻¹ •
        globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k)) - primalOpt f A b))‖ ≤
        (sA ^ 2 / (n * μm)) * ζ k 3 := by
      rw [norm_replicateZ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
        ← mul_assoc]
      have hcoef : Real.sqrt n * (n : ℝ)⁻¹ = 1 / Real.sqrt n := by
        field_simp [hsqrtn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]
      rw [hcoef]
      have hlip := primalOptOfLam_lipschitz h A (avgVec (lam k)) (dualOptCol f A b)
      rw [← primalOpt_def] at hlip
      have hA_bd := (norm_globalCouplingCLM_le A _).trans
        (mul_le_mul_of_nonneg_left hlip (sigmaMaxA_nonneg A))
      calc (1 / Real.sqrt n) * ‖globalCouplingCLM A
            (primalOptOfLam f A (avgVec (lam k)) - primalOpt f A b)‖
          ≤ (1 / Real.sqrt n) * (sA * ((sA / μm) * ‖avgVec (lam k) - dualOptCol f A b‖)) := by
            exact mul_le_mul_of_nonneg_left hA_bd (by positivity)
        _ = (sA ^ 2 / (n * μm)) * (Real.sqrt n * ‖avgVec (lam k) - dualOptCol f A b‖) := by
            field_simp [hsqrtn_pos.ne', hn_pos.ne', hμm_pos.ne']
            rw [Real.sq_sqrt hn_pos.le]
            ring
    have htri : ‖z (k + 1)‖ ≤ ζ (k + 1) 0 +
        ‖replicateZ n (avgVec (z (k + 1)) -
          (n : ℝ)⁻¹ • (globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k))) - b))‖ +
        ‖replicateZ n ((n : ℝ)⁻¹ •
          globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k)) - primalOpt f A b))‖ := by
      conv_lhs => rw [hsplit]
      calc ‖(z (k + 1) - replicateZ n (avgVec (z (k + 1)))) +
            replicateZ n (avgVec (z (k + 1)) -
              (n : ℝ)⁻¹ • (globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k))) - b)) +
            replicateZ n ((n : ℝ)⁻¹ •
              globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k)) - primalOpt f A b))‖
          ≤ ‖(z (k + 1) - replicateZ n (avgVec (z (k + 1)))) +
              replicateZ n (avgVec (z (k + 1)) -
                (n : ℝ)⁻¹ • (globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k))) - b))‖ +
            ‖replicateZ n ((n : ℝ)⁻¹ •
              globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k)) - primalOpt f A b))‖ :=
            norm_add_le _ _
        _ ≤ ζ (k + 1) 0 +
            ‖replicateZ n (avgVec (z (k + 1)) -
              (n : ℝ)⁻¹ • (globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k))) - b))‖ +
            ‖replicateZ n ((n : ℝ)⁻¹ •
              globalCouplingCLM A (primalOptOfLam f A (avgVec (lam k)) - primalOpt f A b))‖ := by
            gcongr; exact norm_add_le _ _
    linarith
  have hlam_diff_bd : ζ (k + 1) 2 ≤
      β * σ * ζ k 0 + (1 + σ + β * sA * sbA / (Real.sqrt n * μm)) * ζ k 1 +
        (β * sbA ^ 2 / μm) * ζ k 2 + (β * sA ^ 2 / (n * μm)) * ζ k 3 +
        β * (sbA + sA / Real.sqrt n) * δ (k + 1) + β * sbA * δ k := by
    change ‖lam (k + 1) - lamPrev lam (k + 1)‖ ≤ _
    rw [lamPrev_succ]
    have hfix : Matrix.kronIdMap W (replicateZ n (avgVec (lam k))) =
        replicateZ n (avgVec (lam k)) := by
      ext i m
      rw [Matrix.kronIdMap_apply]
      simp_rw [replicateZ_apply, ← Finset.sum_smul,
        (Matrix.isBalancedConsensus_iff_sum.mp hbal).1 i, one_smul]
    have hident : lam (k + 1) - lam k =
        Matrix.kronIdMap (W - 1) (lam k - replicateZ n (avgVec (lam k))) +
          β • Matrix.kronIdMap W (z (k + 1)) := by
      rw [hseq.step_lam k, iddgtLamUpdate_def, map_add, map_smul, Matrix.kronIdMap_sub,
        LinearMap.sub_apply, Matrix.kronIdMap_id, LinearMap.id_apply, map_sub, hfix]
      abel
    have hcons_sub : ‖Matrix.kronIdMap (W - 1) (lam k - replicateZ n (avgVec (lam k)))‖ ≤
        (1 + σ) * ζ k 1 := by
      have h := Matrix.norm_kronIdMap_sub_one_le W (lam k)
      rwa [← replicateZ_avgVec, ← consensusCoeff_eq_l2OpNorm] at h
    have hWz : ‖Matrix.kronIdMap W (z (k + 1))‖ ≤ ‖z (k + 1)‖ :=
      Matrix.norm_kronIdMap_le_of_isBalancedConsensus hbal
        (by rw [← consensusCoeff_eq_l2OpNorm]; exact (consensusCoeff_lt_one hW).le) (z (k + 1))
    have htri : ‖lam (k + 1) - lam k‖ ≤ (1 + σ) * ζ k 1 + β * ‖z (k + 1)‖ := by
      rw [hident]
      have hsm : ‖β • Matrix.kronIdMap W (z (k + 1))‖ ≤ β * ‖z (k + 1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hβ0.le]
        exact mul_le_mul_of_nonneg_left hWz hβ0.le
      exact (norm_add_le _ _).trans (add_le_add hcons_sub hsm)
    calc ‖lam (k + 1) - lam k‖
        ≤ (1 + σ) * ζ k 1 + β * ‖z (k + 1)‖ := htri
      _ ≤ (1 + σ) * ζ k 1 + β * (σ * ζ k 0 + (sA * sbA / (Real.sqrt n * μm)) * ζ k 1 +
            (sbA ^ 2 / μm) * ζ k 2 + (sA ^ 2 / (n * μm)) * ζ k 3 +
            (sbA + sA / Real.sqrt n) * δ (k + 1) + sbA * δ k) := by gcongr
      _ = β * σ * ζ k 0 + (1 + σ + β * sA * sbA / (Real.sqrt n * μm)) * ζ k 1 +
            (β * sbA ^ 2 / μm) * ζ k 2 + (β * sA ^ 2 / (n * μm)) * ζ k 3 +
            β * (sbA + sA / Real.sqrt n) * δ (k + 1) + β * sbA * δ k := by ring
  have havg_lam_bd : ζ (k + 1) 3 ≤
      (β * sA * sbA / (Real.sqrt n * μm)) * ζ k 1 + ν * ζ k 3 +
        (β * sA / Real.sqrt n) * δ (k + 1) := by
    change Real.sqrt n * ‖avgVec (lam (k + 1)) - dualOptCol f A b‖ ≤ _
    have havg_mem0 : avgVec (lam 0) ∈ colSpace A := by
      have h0 : avgVec (lam 0) = 0 := by rw [hlam0, avgVec_def]; simp
      rw [h0]
      exact (colSpace A).zero_mem
    have havg_memk : avgVec (lam k) ∈ colSpace A :=
      avgLam_mem_colSpace hbal hfeas hseq havg_mem0 k
    have hα0 : 0 < β / n := div_pos hβ0 hn_pos
    have hα_lt : β / n < 2 * μm / sA ^ 2 := by
      rw [div_lt_div_iff₀ hn_pos (sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA))]
      rw [lt_div_iff₀ (sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA))] at hβ_lt
      change β * sA ^ 2 < 2 * μm * n
      linarith
    have hcont := contraction_step h A b hA hfeas hα0 hα_lt havg_memk
    have hsplit : avgVec (lam (k + 1)) - dualOptCol f A b =
        (dualAscentStep f A b (β / n) (avgVec (lam k)) - dualOptCol f A b) +
        (β / n) • globalCouplingCLM A
          (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k))) +
        (β / n) • globalCouplingCLM A (x (k + 1) - primalFullOpt f A (lam k)) := by
      rw [havg.2.2.2 k, dualAscentStep_def, dualGrad_def, map_sub, map_sub]
      simp only [smul_sub]
      abel
    have hterm2 : ‖(β / n) • globalCouplingCLM A
        (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k)))‖ ≤
        (β * sA * sbA / (n * μm)) * ζ k 1 := by
      rw [norm_smul, Real.norm_of_nonneg hα0.le]
      have hlip := primalFullOpt_lipschitz h A (lam k) (replicateZ n (avgVec (lam k)))
      rw [← primalOptOfLam_def] at hlip
      have hA_bd := (norm_globalCouplingCLM_le A _).trans
        (mul_le_mul_of_nonneg_left hlip (sigmaMaxA_nonneg A))
      calc (β / n) * ‖globalCouplingCLM A
            (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k)))‖
          ≤ (β / n) * (sA * ((sbA / μm) * ζ k 1)) :=
            mul_le_mul_of_nonneg_left hA_bd hα0.le
        _ = (β * sA * sbA / (n * μm)) * ζ k 1 := by ring
    have hterm3 : ‖(β / n) • globalCouplingCLM A (x (k + 1) - primalFullOpt f A (lam k))‖ ≤
        (β * sA / n) * δ (k + 1) := by
      rw [norm_smul, Real.norm_of_nonneg hα0.le]
      have hA_bd := (norm_globalCouplingCLM_le A _).trans
        (mul_le_mul_of_nonneg_left (herr k) (sigmaMaxA_nonneg A))
      calc (β / n) * ‖globalCouplingCLM A (x (k + 1) - primalFullOpt f A (lam k))‖
          ≤ (β / n) * (sA * δ (k + 1)) := mul_le_mul_of_nonneg_left hA_bd hα0.le
        _ = (β * sA / n) * δ (k + 1) := by ring
    have htri : ‖avgVec (lam (k + 1)) - dualOptCol f A b‖ ≤
        ν * ‖avgVec (lam k) - dualOptCol f A b‖ +
          (β * sA * sbA / (n * μm)) * ζ k 1 + (β * sA / n) * δ (k + 1) := by
      have h1 : ‖avgVec (lam (k + 1)) - dualOptCol f A b‖ ≤
          ‖dualAscentStep f A b (β / n) (avgVec (lam k)) - dualOptCol f A b‖ +
          ‖(β / n) • globalCouplingCLM A
            (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k)))‖ +
          ‖(β / n) • globalCouplingCLM A (x (k + 1) - primalFullOpt f A (lam k))‖ := by
        rw [hsplit]
        calc ‖(dualAscentStep f A b (β / n) (avgVec (lam k)) - dualOptCol f A b) +
              (β / n) • globalCouplingCLM A
                (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k))) +
              (β / n) • globalCouplingCLM A (x (k + 1) - primalFullOpt f A (lam k))‖
            ≤ ‖(dualAscentStep f A b (β / n) (avgVec (lam k)) - dualOptCol f A b) +
                (β / n) • globalCouplingCLM A
                  (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k)))‖ +
              ‖(β / n) • globalCouplingCLM A (x (k + 1) - primalFullOpt f A (lam k))‖ :=
              norm_add_le _ _
          _ ≤ ‖dualAscentStep f A b (β / n) (avgVec (lam k)) - dualOptCol f A b‖ +
              ‖(β / n) • globalCouplingCLM A
                (primalFullOpt f A (lam k) - primalOptOfLam f A (avgVec (lam k)))‖ +
              ‖(β / n) • globalCouplingCLM A (x (k + 1) - primalFullOpt f A (lam k))‖ := by
              gcongr; exact norm_add_le _ _
      linarith
    have hmul := mul_le_mul_of_nonneg_left htri hsqrtn_pos.le
    calc Real.sqrt n * ‖avgVec (lam (k + 1)) - dualOptCol f A b‖
        ≤ Real.sqrt n * (ν * ‖avgVec (lam k) - dualOptCol f A b‖ +
            (β * sA * sbA / (n * μm)) * ζ k 1 + (β * sA / n) * δ (k + 1)) := hmul
      _ = (β * sA * sbA / (Real.sqrt n * μm)) * ζ k 1 + ν * ζ k 3 +
            (β * sA / Real.sqrt n) * δ (k + 1) := by
          change Real.sqrt n * (ν * ‖avgVec (lam k) - dualOptCol f A b‖ +
              (β * sA * sbA / (n * μm)) * ζ k 1 + (β * sA / n) * δ (k + 1)) =
            (β * sA * sbA / (Real.sqrt n * μm)) * ζ k 1 +
              ν * (Real.sqrt n * ‖avgVec (lam k) - dualOptCol f A b‖) +
              (β * sA / Real.sqrt n) * δ (k + 1)
          field_simp [hsqrtn_pos.ne', hn_pos.ne', hμm_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
          ring
  intro i
  fin_cases i
  · change iddgtErrorVec f A b z lam (k + 1) 0 ≤
      (iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam k) 0 +
        (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ k) 0
    rw [iddgtMatrix_mulVec_zero, iddgtInputMatrix_mulVec_zero, iddgtInexactVec_zero,
      iddgtInexactVec_one]
    linarith
  · change iddgtErrorVec f A b z lam (k + 1) 1 ≤
      (iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam k) 1 +
        (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ k) 1
    rw [iddgtMatrix_mulVec_one, iddgtInputMatrix_mulVec_one, iddgtInexactVec_zero,
      iddgtInexactVec_one]
    linarith
  · change iddgtErrorVec f A b z lam (k + 1) 2 ≤
      (iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam k) 2 +
        (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ k) 2
    rw [iddgtMatrix_mulVec_two, iddgtInputMatrix_mulVec_two, iddgtInexactVec_zero,
      iddgtInexactVec_one]
    linarith
  · change iddgtErrorVec f A b z lam (k + 1) 3 ≤
      (iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam k) 3 +
        (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ k) 3
    rw [iddgtMatrix_mulVec_three, iddgtInputMatrix_mulVec_three, iddgtInexactVec_zero]
    exact havg_lam_bd

private lemma iddgtMatrix_pow_nonneg {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (W : Matrix (Fin n) (Fin n) ℝ) (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    Matrix.IsEntrywiseNonneg (iddgtMatrix W A μ l β ^ m) := by
  have hM := iddgtMatrix_nonneg h W A hβ
  induction m with
  | zero =>
    rw [pow_zero]
    intro i j
    change 0 ≤ (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ]
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (hM r j)

/-- **Lemma `key_lemma`** (`iDDGT.tex:697-732`, proof `1002-1107`):
Iterated linear matrix inequality `ζ^k ≤ M^k ζ^0 + ∑_{j=0}^{k-1} M^{k-1-j} H ξ^j` for all `k ≥ 1`
(repaired to require `λ^{-1} = λ^0 = 0`, `‖x^0 - x^*(λ^0)‖ ≤ δ^0`, `A ≠ 0`, feasibility, and
`λ^*_c = dualOptCol f A b`). -/
theorem key_lemma {n p : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsValidMixingMatrix W)
    {A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ}
    {b : EuclideanSpace ℝ (Fin p)} (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < 2 * n * muMin μ / sigmaMaxA A ^ 2)
    {x : ℕ → StackedX d} {z lam : ℕ → StackedZ n p} {δ : ℕ → ℝ}
    (hseq : IsIDDGTSeq W A b β x z lam) (hlam0 : lam 0 = 0)
    (herr0 : ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ 0)
    (herr : ∀ m : ℕ, ‖x (m + 1) - primalFullOpt f A (lam m)‖ ≤ δ (m + 1)) :
    ∀ k : ℕ, ∀ i : Fin 4,
      iddgtErrorVec f A b z lam k i ≤
        ((iddgtMatrix W A μ l β ^ k) *ᵥ iddgtErrorVec f A b z lam 0) i +
          ∑ j ∈ Finset.range k,
            ((iddgtMatrix W A μ l β ^ (k - 1 - j)) *ᵥ
              (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ j)) i := by
  intro k
  induction k with
  | zero =>
    intro i
    simp
  | succ k ih =>
    intro i
    have hstep := key_lemma_step h hW hA hfeas hβ0 hβ_lt hseq hlam0 herr0 herr k i
    have hM := iddgtMatrix_nonneg h W A hβ0.le
    let u : Fin 4 → ℝ := (iddgtMatrix W A μ l β ^ k) *ᵥ iddgtErrorVec f A b z lam 0
    let v : ℕ → Fin 4 → ℝ := fun j ↦
      (iddgtMatrix W A μ l β ^ (k - 1 - j)) *ᵥ (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ j)
    have hmul : (iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam k) i ≤
        (iddgtMatrix W A μ l β *ᵥ (u + ∑ j ∈ Finset.range k, v j)) i := by
      refine mulVec_add_mul_smul_nonneg hM (fun r ↦ ?_) i
      simpa only [Pi.add_apply, Finset.sum_apply, u, v] using ih r
    have hpow_succ : (iddgtMatrix W A μ l β *ᵥ u) i =
        ((iddgtMatrix W A μ l β ^ (k + 1)) *ᵥ iddgtErrorVec f A b z lam 0) i := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    have hsum_push : (iddgtMatrix W A μ l β *ᵥ (∑ j ∈ Finset.range k, v j)) i =
        ∑ j ∈ Finset.range k,
          ((iddgtMatrix W A μ l β ^ (k - j)) *ᵥ
            (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ j)) i := by
      have hlin : ∀ s : Finset ℕ, iddgtMatrix W A μ l β *ᵥ (∑ j ∈ s, v j) =
          ∑ j ∈ s, iddgtMatrix W A μ l β *ᵥ v j := fun s ↦ by
        classical
        induction s using Finset.induction with
        | empty => simp [Matrix.mulVec_zero]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Matrix.mulVec_add, ihs, Finset.sum_insert ha]
      rw [hlin (Finset.range k), Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hsucc : k - j = (k - 1 - j) + 1 := by omega
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, ← pow_succ', ← hsucc]
    have hsplit_mv : (iddgtMatrix W A μ l β *ᵥ (u + ∑ j ∈ Finset.range k, v j)) i =
        ((iddgtMatrix W A μ l β ^ (k + 1)) *ᵥ iddgtErrorVec f A b z lam 0) i +
          ∑ j ∈ Finset.range k,
            ((iddgtMatrix W A μ l β ^ (k - j)) *ᵥ
              (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ j)) i := by
      rw [Matrix.mulVec_add, Pi.add_apply, hpow_succ, hsum_push]
    have hrange_succ : ∑ j ∈ Finset.range (k + 1),
        ((iddgtMatrix W A μ l β ^ (k + 1 - 1 - j)) *ᵥ
          (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ j)) i =
        (∑ j ∈ Finset.range k,
          ((iddgtMatrix W A μ l β ^ (k - j)) *ᵥ
            (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ j)) i) +
        (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ k) i := by
      rw [Finset.sum_range_succ]
      simp [pow_zero]
    linarith

end KeyLMI

/-! ### 3. Case-1 Counterexamples for `Lemma key_lemma` -/

section KeyLMICounterexamples

/-- **Case-1 counterexample (`key_lemma` missing initial error bound `‖x^0 - x^*(λ^0)‖ ≤ δ^0`)**:
with `n = 2`, `f_i(x_i) = x_i^2 / 2`, `A_i = I_1`, `b = 0`, `W = completeConsensus (Fin 2)`
(`σ = 0`), `β = 1 / 2`, `δ^k = 0`, `λ^0 = 0`, `x^0 = ([1], [-1])`, and `x^{k+1} = x^*(λ^k)`
(so `‖x^{k+1} - x^*(λ^k)‖ ≤ δ^{k+1}` for all `k ≥ 0`), we have
`ζ^1_0 = √2 > 0 = (M ζ^0 + H ξ^0)_0`. -/
theorem key_lemma_missing_init_error_counterexample :
    let n := 2
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let f : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun _ x ↦ x
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let l : Fin 2 → ℝ := fun _ ↦ 1
    let W := Matrix.completeConsensus (Fin 2)
    let A : ∀ i : Fin 2, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let β : ℝ := 1 / 2
    let x0 : StackedX d := WithLp.toLp 2 fun i : Fin 2 ↦
      WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1]
    let x : ℕ → StackedX d := fun k ↦ if k = 0 then x0 else 0
    let z := iddgtSeqZ W A b x
    let lam := iddgtSeqLam W A b β x 0
    let δ : ℕ → ℝ := fun _ ↦ 0
    AgentSmoothStrongConvex f g μ l ∧ IsValidMixingMatrix W ∧
      globalCouplingCLM A ≠ 0 ∧ IsCoupledProblemFeasible A b ∧
      0 < β ∧ β < 2 * n * muMin μ / sigmaMaxA A ^ 2 ∧
      IsIDDGTSeq W A b β x z lam ∧ lam 0 = 0 ∧
      (∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ δ (k + 1)) ∧
      ((iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam 0) 0 +
        (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ 0) 0) <
        iddgtErrorVec f A b z lam 1 0 := by
  intro n d f g μ l W A b β x0 x z lam δ
  have hsc : ∀ i : Fin 2, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex, show (fun u : EuclideanSpace ℝ (Fin 1) ↦
      f 0 u - 1 / 2 * ‖u‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun u ↦ by dsimp [f]; ring]
    exact convexOn_const (0 : ℝ) convex_univ
  have hsm : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (g i) :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hAssump : AgentSmoothStrongConvex f g μ l :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hsc, hsm⟩
  have hposW : ∀ i j : Fin 2, 0 < W i j := fun i j ↦ by
    simp [W, Matrix.completeConsensus_apply]
  have hW : IsValidMixingMatrix W := by
    refine (isValidMixingMatrix_def W).mpr ⟨?_, ?_, fun i ↦ hposW i i⟩
    · exact ⟨fun i j ↦ (hposW i j).le, 1, Nat.one_pos, fun i j ↦ by simpa using hposW i j⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ (hposW i j).le, ?_, ?_⟩ <;>
        intro k <;> simp [W, Matrix.completeConsensus_apply]
  let e0 : StackedX d := WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then WithLp.toLp 2 ![1] else 0
  have hAe0 : globalCouplingCLM A e0 = WithLp.toLp 2 ![1] := by
    ext j
    simp [globalCouplingCLM_apply, localCLM_apply, e0, A, Matrix.toEuclideanLin]
  have hA_ne : globalCouplingCLM A ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hAe0
    simp [h0] at hv
  have hσ0 : consensusCoeff W = 0 := by
    simp [consensusCoeff_def, W]
  have hσ_max_le : sigmaMaxA A ≤ Real.sqrt 2 := by
    rw [sigmaMaxA_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun u ↦ ?_
    have hnorm_u : ‖u‖ ^ 2 = (u 0 0) ^ 2 + (u 1 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hAu_sq : ‖globalCouplingCLM A u‖ ^ 2 = (u 0 0 + u 1 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, globalCouplingCLM_apply, Fin.sum_univ_two, localCLM_apply, A]
      have h0 : ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u 0)).ofLp 0 = u 0 0 := by
        simp [Matrix.toEuclideanLin]
      have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u 1)).ofLp 0 = u 1 0 := by
        simp [Matrix.toEuclideanLin]
      simp [PiLp.add_apply]
    have hsq : ‖globalCouplingCLM A u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hAu_sq, hnorm_u]
      nlinarith [sq_nonneg (u 0 0 - u 1 0)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u))
  have hβ_lt : β < 2 * n * muMin μ / sigmaMaxA A ^ 2 := by
    have hμm : muMin μ = 1 := by rw [muMin_def]; simp [μ]
    have hσ_sq_pos : 0 < sigmaMaxA A ^ 2 := sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA_ne)
    have hσ_sq_le : sigmaMaxA A ^ 2 ≤ 2 := by
      have h1 := pow_le_pow_left₀ (sigmaMaxA_nonneg A) hσ_max_le 2
      rwa [Real.sq_sqrt (by norm_num)] at h1
    rw [lt_div_iff₀ hσ_sq_pos, hμm]
    dsimp only [β, n]
    nlinarith
  have hopt0 : ∀ i : Fin 2, primalBlockOpt f A (0 : EuclideanSpace ℝ (Fin 1)) i = 0 := fun i ↦ by
    have hgrad := grad_primalBlockOpt hAssump A 0 i
    simpa [g] using hgrad
  have hlam_eq0 : ∀ m : ℕ, lam m = 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hWz : Matrix.kronIdMap W (z (m + 1)) = 0 := by
        rw [← replicateZ_avgVec]
        have hbalW := Matrix.IsBalancedConsensus.of_mem_doublyStochastic
          ((isValidMixingMatrix_def W).mp hW).2.1
        have havg := (average_z hbalW (iddgtSeq_isIDDGTSeq W A b β x 0)).1 (m + 1)
        have hx0 : x (m + 1) = 0 := by simp [x]
        rw [havg, hx0, map_zero, sub_self, smul_zero, replicateZ_zero]
      have hid := iddgtSeqLam_succ W A b β x 0 m
      change lam (m + 1) = iddgtLamUpdate W β (lam m) (z (m + 1)) at hid
      rw [hid, iddgtLamUpdate_def, ih, zero_add, map_smul, hWz, smul_zero]
  have herr_k : ∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ δ (k + 1) := fun k ↦ by
    have hx1 : x (k + 1) = 0 := by simp [x]
    have hopt_lam : primalFullOpt f A (lam k) = 0 := by
      ext i j
      rw [primalFullOpt_apply, hlam_eq0 k, PiLp.zero_apply, hopt0 i, PiLp.zero_apply]
    simp [hx1, hopt_lam, δ]
  have hRHS0 : (iddgtMatrix W A μ l β *ᵥ iddgtErrorVec f A b z lam 0) 0 +
      (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ 0) 0 = 0 := by
    have hζ1 : iddgtErrorVec f A b z lam 0 1 = 0 := by
      simp [iddgtErrorVec, lam, avgVec_def]
    have hζ2 : iddgtErrorVec f A b z lam 0 2 = 0 := by
      simp [iddgtErrorVec, lam]
    have hζ3 : iddgtErrorVec f A b z lam 0 3 = 0 := by
      have hfeas : IsCoupledProblemFeasible A b :=
        (isCoupledProblemFeasible_def A b).mpr ⟨0, map_zero _⟩
      have hg0 : dualGrad f A b 0 = 0 := by
        rw [dualGrad_def]
        have hp0 : primalOptOfLam f A (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
          ext i j; simp [hopt0]
        rw [hp0, map_zero, sub_zero]
      have hα_pos : (0 : ℝ) < 1 / 2 := by norm_num
      have hα_lt : (1 / 2 : ℝ) < 2 * muMin μ / sigmaMaxA A ^ 2 := by
        have hμm : muMin μ = 1 := by rw [muMin_def]; simp [μ]
        have hσ_sq_pos : 0 < sigmaMaxA A ^ 2 := sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA_ne)
        have hσ_sq_le : sigmaMaxA A ^ 2 ≤ 2 := by
          have h1 := pow_le_pow_left₀ (sigmaMaxA_nonneg A) hσ_max_le 2
          rwa [Real.sq_sqrt (by norm_num)] at h1
        rw [lt_div_iff₀ hσ_sq_pos, hμm]
        nlinarith
      have hstep0 : dualAscentStep f A b (1 / 2) 0 = 0 := by
        rw [dualAscentStep_def, hg0, smul_zero, add_zero]
      have hcont := contraction_step hAssump A b hA_ne hfeas hα_pos hα_lt (colSpace A).zero_mem
      rw [hstep0] at hcont
      have hrate_lt : dualAscentRate A μ l (1 / 2) < 1 :=
        (dualAscentRate_mem_Ico hAssump A hA_ne hα_pos hα_lt).2
      have hnorm0 : ‖0 - dualOptCol f A b‖ = 0 := by nlinarith [norm_nonneg (0 - dualOptCol f A b)]
      have hoptCol : dualOptCol f A b = 0 := by
        rw [zero_sub, norm_neg, norm_eq_zero] at hnorm0
        exact hnorm0
      simp [iddgtErrorVec, lam, avgVec_def, hoptCol]
    rw [iddgtMatrix_mulVec_zero, iddgtInputMatrix_mulVec_zero]
    change consensusCoeff W * iddgtErrorVec f A b z lam 0 0 +
        sigmaMaxBoldA A ^ 2 / muMin μ * iddgtErrorVec f A b z lam 0 2 +
        (sigmaMaxBoldA A * iddgtInexactVec δ 0 0 + sigmaMaxBoldA A * iddgtInexactVec δ 0 1) = 0
    rw [hσ0, hζ2]
    simp [iddgtInexactVec_zero, iddgtInexactVec_one, δ]
  have hLHS_pos : 0 < iddgtErrorVec f A b z lam 1 0 := by
    have hz1_0 : z 1 0 = WithLp.toLp 2 ![-1] := by
      have hid := iddgtSeqZ_succ W A b x 0
      change z 1 = iddgtZUpdate W A (z 0) (x 0) (x 1) at hid
      rw [hid, iddgtZUpdate_apply]
      have hz0_sum : ∑ j : Fin 2, W 0 j • z 0 j = 0 := by
        rw [Fin.sum_univ_two]
        have hz00 : z 0 0 = WithLp.toLp 2 ![1] := by
          ext k; simp [z, x, x0, A, b, localCLM_apply, Matrix.toEuclideanLin]
        have hz01 : z 0 1 = WithLp.toLp 2 ![-1] := by
          ext k; simp [z, x, x0, A, b, localCLM_apply, Matrix.toEuclideanLin]
        ext k
        simp [W, Matrix.completeConsensus_apply, hz00, hz01]
      have hx10 : x 1 0 = 0 := by simp [x]
      ext k
      simp [hz0_sum, x, x0, A, localCLM_apply, Matrix.toEuclideanLin]
    have havg_z1 : avgVec (z 1) = 0 := by
      have hbalW := Matrix.IsBalancedConsensus.of_mem_doublyStochastic
        ((isValidMixingMatrix_def W).mp hW).2.1
      rw [(average_z hbalW (iddgtSeq_isIDDGTSeq W A b β x 0)).1 1]
      have hx1 : x 1 = 0 := by simp [x]
      simp [hx1, b]
    have hne : z 1 - replicateZ 2 (avgVec (z 1)) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (fun u : StackedZ 2 1 ↦ (u 0) 0) h0
      simp [havg_z1, hz1_0] at hv
    exact norm_pos_iff.mpr hne
  refine ⟨hAssump, hW, hA_ne, (isCoupledProblemFeasible_def A b).mpr ⟨0, map_zero _⟩,
    by norm_num [β], hβ_lt, iddgtSeq_isIDDGTSeq W A b β x 0, rfl, herr_k, ?_⟩
  linarith

/-- **Case-1 counterexample (`key_lemma` requires column-space dual optimum `λ^*_c`)**:
for rank-deficient `A_0 = [[1], [0]] : ℝ^{1} → ℝ^{2}`, `λ^* = (0, 1) ∈ ker(Aᵀ)` maximizes `dualObj`
on `ℝ^2`, all hypotheses of `key_lemma` hold at `x^k = 0, z^k = 0, λ^k = 0, δ^k = 0, β = 1/2`,
yet using `λ^*` in row `3` of `ζ^k` yields `1 = ζ^1_3 > (M ζ^0 + H ξ^0)_3 = 1/2`. -/
theorem key_lemma_arbitrary_dual_opt_counterexample :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let f : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun _ x ↦ x
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let l : Fin 1 → ℝ := fun _ ↦ 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : ∀ i : Fin 1, Matrix (Fin 2) (Fin (d i)) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let β : ℝ := 1 / 2
    let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x : ℕ → StackedX d := fun _ ↦ 0
    let z := iddgtSeqZ W A b x
    let lam := iddgtSeqLam W A b β x 0
    let δ : ℕ → ℝ := fun _ ↦ 0
    AgentSmoothStrongConvex f g μ l ∧ IsValidMixingMatrix W ∧
      globalCouplingCLM A ≠ 0 ∧ IsCoupledProblemFeasible A b ∧
      0 < β ∧ β < 2 * (1 : ℕ) * muMin μ / sigmaMaxA A ^ 2 ∧
      IsIDDGTSeq W A b β x z lam ∧ lam 0 = 0 ∧
      ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ 0 ∧
      (∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ δ (k + 1)) ∧
      IsMaxOn (dualObj f A b) Set.univ lamStar ∧
      ((iddgtMatrix W A μ l β *ᵥ ![0, 0, 0, Real.sqrt 1 * ‖avgVec (lam 0) - lamStar‖]) 3 +
        (iddgtInputMatrix W A β *ᵥ iddgtInexactVec δ 0) 3) <
        Real.sqrt 1 * ‖avgVec (lam 1) - lamStar‖ := by
  intro d f g μ l W A b β lamStar x z lam δ
  have hsc : ∀ i : Fin 1, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex, show (fun u : EuclideanSpace ℝ (Fin 1) ↦
      f 0 u - 1 / 2 * ‖u‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun u ↦ by dsimp [f]; ring]
    exact convexOn_const (0 : ℝ) convex_univ
  have hsm : ∀ i : Fin 1, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (g i) :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hAssump : AgentSmoothStrongConvex f g μ l :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hsc, hsm⟩
  have hW : IsValidMixingMatrix W := by
    refine (isValidMixingMatrix_def W).mpr ⟨?_, ?_, fun i ↦ by fin_cases i; simp [W]⟩
    · exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp [W], 1, Nat.one_pos,
        fun i j ↦ by fin_cases i; fin_cases j; simp [W]⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ by fin_cases i; fin_cases j; simp [W],
        fun i ↦ by fin_cases i; simp [W], fun j ↦ by fin_cases j; simp [W]⟩
  have hA_apply : ∀ u : StackedX d, globalCouplingCLM A u = WithLp.toLp 2 ![u 0 0, 0] := fun u ↦ by
    ext j
    fin_cases j <;>
      simp [globalCouplingCLM_apply, localCLM_apply, A, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct]
  have hnormA : ∀ u : StackedX d, ‖globalCouplingCLM A u‖ = ‖u‖ := fun u ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hA_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq]
  let e0 : StackedX d := WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 ![1]
  have he0_norm : ‖e0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [PiLp.norm_sq_eq_of_L2, e0]
  have hA_ne : globalCouplingCLM A ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖globalCouplingCLM A e0‖ = 0 := by simp [h0]
    rw [hnormA e0, he0_norm] at hnorm0
    norm_num at hnorm0
  have hσ_max : sigmaMaxA A = 1 := by
    rw [sigmaMaxA_def]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [hnormA u, one_mul]) ?_
    have hle := (globalCouplingCLM A).le_opNorm e0
    rwa [hnormA e0, he0_norm, mul_one] at hle
  have hσ_min : sigmaMinA A = 1 := by
    obtain ⟨v, _, hv_norm, hv_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA_ne
    rw [sigmaMinA_def, ← hv_eq, hnormA v, hv_norm]
  have hμm : muMin μ = 1 := by rw [muMin_def]; simp [μ]
  have hlM : lMax l = 1 := by rw [lMax_def]; simp [l]
  have hβ_lt : β < 2 * (1 : ℕ) * muMin μ / sigmaMaxA A ^ 2 := by
    rw [hμm, hσ_max]; norm_num [β]
  have hz_zero : ∀ k : ℕ, z k = 0 := fun k ↦ by
    induction k with
    | zero => ext i j; simp [z, x, b, localCLM_apply]
    | succ k ih =>
      have hid := iddgtSeqZ_succ W A b x k
      change z (k + 1) = iddgtZUpdate W A (z k) (x k) (x (k + 1)) at hid
      rw [hid, iddgtZUpdate_def, ih, map_zero, zero_add]
      simp [x]
  have hlam_zero : ∀ k : ℕ, lam k = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hid := iddgtSeqLam_succ W A b β x 0 k
      change lam (k + 1) = iddgtLamUpdate W β (lam k) (z (k + 1)) at hid
      rw [hid, iddgtLamUpdate_def, ih, hz_zero (k + 1), smul_zero, add_zero, map_zero]
  have hopt0 : primalFullOpt f A 0 = 0 := by
    ext i j
    have hg := grad_primalBlockOpt hAssump A 0 i
    simpa [g] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) hg
  have herr_all : ∀ k : ℕ, ‖x k - primalFullOpt f A (lam k)‖ ≤ δ k := fun k ↦ by
    simp [x, hlam_zero k, hopt0, δ]
  have hdual_opt : IsMaxOn (dualObj f A b) Set.univ lamStar := by
    intro v _
    have hv_val : dualObj f A b v ≤ 0 := by
      rw [dualObj_eq_eval hAssump A b v]
      have h0 := primalOptOfLam_isMinOn hAssump A b v (mem_univ (0 : StackedX d))
      change totalCost f (primalOptOfLam f A v) +
          ⟪v, globalCouplingCLM A (primalOptOfLam f A v) - b⟫_ℝ ≤
        totalCost f (0 : StackedX d) + ⟪v, globalCouplingCLM A (0 : StackedX d) - b⟫_ℝ at h0
      have hzero : totalCost f (0 : StackedX d) +
          ⟪v, globalCouplingCLM A (0 : StackedX d) - b⟫_ℝ = 0 := by
        simp [totalCost_def, f, b]
      exact h0.trans_eq hzero
    have hstar_val : dualObj f A b lamStar = 0 := by
      have hadj0 : (globalCouplingCLM A).adjoint lamStar = 0 := by
        refine ext_inner_right ℝ fun u ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, hA_apply u, PiLp.inner_apply,
          Fin.sum_univ_two]
        simp [lamStar]
      have hpr0 : primalOptOfLam f A lamStar = 0 := by
        have h1 := primalOptOfLam_eq_dualPrimalMap hAssump A lamStar
        rw [hadj0, neg_zero] at h1
        have h2 := primalOptOfLam_eq_dualPrimalMap hAssump A 0
        rw [map_zero, neg_zero] at h2
        rw [h1, ← h2, primalOptOfLam_def, replicateZ_zero]
        exact hopt0
      rw [dualObj_eq_eval hAssump A b lamStar, hpr0]
      simp [totalCost_def, f, b]
    exact hv_val.trans_eq hstar_val.symm
  have hlamStar_norm : ‖lamStar‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, lamStar]
  have hν : dualAscentRate A μ l (β / (1 : ℕ)) = 1 / 2 := by
    rw [dualAscentRate_def, hσ_max, hσ_min, hμm, hlM]
    norm_num [β]
  have havg0 : avgVec (lam 0) = 0 := by simp [lam, avgVec_def]
  have havg1 : avgVec (lam 1) = 0 := by rw [hlam_zero 1]; simp [avgVec_def]
  refine ⟨hAssump, hW, hA_ne, (isCoupledProblemFeasible_def A b).mpr ⟨0, map_zero _⟩,
    by norm_num [β], hβ_lt, iddgtSeq_isIDDGTSeq W A b β x 0, rfl, herr_all 0,
    fun k ↦ by simp [x, hlam_zero k, hopt0, δ], hdual_opt, ?_⟩
  rw [iddgtMatrix_mulVec_three, iddgtInputMatrix_mulVec_three, iddgtInexactVec_zero]
  have hv1 : (![0, 0, 0, Real.sqrt 1 * ‖avgVec (lam 0) - lamStar‖] : Fin 4 → ℝ) 1 = 0 := rfl
  have hv3 : (![0, 0, 0, Real.sqrt 1 * ‖avgVec (lam 0) - lamStar‖] : Fin 4 → ℝ) 3 =
      Real.sqrt 1 * ‖avgVec (lam 0) - lamStar‖ := rfl
  rw [hv1, hv3, mul_zero, zero_add, hν, havg0, havg1, zero_sub, norm_neg, hlamStar_norm,
    Real.sqrt_one]
  dsimp only [δ]
  norm_num


end KeyLMICounterexamples

end Papers.arxiv_2309_06330

end
