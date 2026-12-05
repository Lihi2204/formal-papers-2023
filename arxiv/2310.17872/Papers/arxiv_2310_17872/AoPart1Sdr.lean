module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangxin Qian, Jun Zhao, "User Association
   and Resource Allocation in Large Language Model Based Mobile Edge Computing System over 6G
   Wireless Communications", arXiv:2310.17872 (v1), https://arxiv.org/abs/2310.17872v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Hungarian
public import PaperLib.Optimization.Conic.SemidefiniteRelaxation
public import Papers.arxiv_2310_17872.AoPart1Qcqp

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AO Part 1: Semidefinite Relaxation (Theorem 2), SDR Convexity, and Hungarian Matching

This module formalizes the second half of Section III-A of
`arXiv:2310.17872v1` (Qian and Zhao, 2023):

1. **Homogenized SDR Problem `\mathcal{P}_3` (Theorem 2)**:
   homogenized `(N + NM + 1) × (N + NM + 1)` matrices `sdrObjMatP1` and `sdrBinaryMatP2` through
   `sdrDelayMatP8` (with the single quadratic matrix `sdrOffloadMatP4` encoding
   `φ_n (φ_n - 1) ≤ 0`), `IsFeasibleP3`, objective decomposition `trace_sdrObjMatP1_eq`,
   rank-1 lifting equivalence `theorem2_sdr_lifting_and_rank1_iff`, rank-1 PSD converse
   `rank1_vecMulVec_eq_homogenizeGram`, `theorem2_sdr_rank1_vecMulVec_iff`, and
   `trace_sdrObjMatP1_vecMulVec_eq`.
2. **Convexity and lower-bound property of `\mathcal{P}_3`**:
   convexity of the feasible set (`convex_isFeasibleP3`), convexity (exact affineness) of the
   trace objective (`convexOn_sdrObj`), and the SDR lower-bound theorems `sdr_lower_bound_qcqp`
   and `sdr_lower_bound_p1`.
3. **SDR continuous extraction, fractional normalization, and Hungarian bipartite matching**:
   `extractSdrVec`, `extractSdrAssoc`, `extractSdrVec_homogenizeGram`,
   `extractSdrAssoc_mem_unitInterval`, `extractSdrOffload_mem_unitInterval`,
   `extractSdrAssoc_sum_row_eq_one`, `normalizeFracAssoc`,
   `normalizeFracAssoc_nonneg_and_sum_le_one`, `normalizeFracAssoc_extractSdrAssoc`,
   `exists_hungarian_full_assignment`, `isFullAssignment_hungarian`,
   `isFeasibleP1_of_isFullAssignment`, `isFeasibleP2_of_isFullAssignment`,
   `exists_hungarian_feasibleP2`, `exists_hungarian_bipartite_matching`, and impossibility
   results `not_exists_fullAssignment_of_gt` and `not_exists_bipartiteMatching_rowSum_eq_one_of_gt`
   when `M < N`.

All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17872.real_mul_sub_one_nonpos_iff`,
  `Papers.arxiv_2310_17872.sdrObjMatP1`, `Papers.arxiv_2310_17872.sdrBinaryMatP2`,
  `Papers.arxiv_2310_17872.sdrRowSumMatP3`, `Papers.arxiv_2310_17872.sdrOffloadMatP4`,
  `Papers.arxiv_2310_17872.sdrBandwidthMatP5`, `Papers.arxiv_2310_17872.sdrPowerMatP6`,
  `Papers.arxiv_2310_17872.sdrFreqMatP7`, `Papers.arxiv_2310_17872.sdrDelayMatP8`,
  `Papers.arxiv_2310_17872.IsFeasibleP3`, `Papers.arxiv_2310_17872.trace_sdrObjMatP1_eq`,
  `Papers.arxiv_2310_17872.theorem2_sdr_lifting_and_rank1_iff`,
  `Papers.arxiv_2310_17872.rank1_vecMulVec_eq_homogenizeGram`,
  `Papers.arxiv_2310_17872.theorem2_sdr_rank1_vecMulVec_iff`,
  `Papers.arxiv_2310_17872.trace_sdrObjMatP1_vecMulVec_eq`.
- `Papers.arxiv_2310_17872.convex_isFeasibleP3`,
  `Papers.arxiv_2310_17872.convexOn_sdrObj`,
  `Papers.arxiv_2310_17872.sdr_lower_bound_qcqp`,
  `Papers.arxiv_2310_17872.sdr_lower_bound_p1`.
- `Papers.arxiv_2310_17872.extractSdrVec`, `Papers.arxiv_2310_17872.extractSdrAssoc`,
  `Papers.arxiv_2310_17872.extractSdrVec_homogenizeGram`,
  `Papers.arxiv_2310_17872.extractSdrAssoc_homogenizeGram`,
  `Papers.arxiv_2310_17872.extractSdrAssoc_mem_unitInterval`,
  `Papers.arxiv_2310_17872.extractSdrOffload_mem_unitInterval`,
  `Papers.arxiv_2310_17872.extractSdrAssoc_sum_row_eq_one`,
  `Papers.arxiv_2310_17872.normalizeFracAssoc`,
  `Papers.arxiv_2310_17872.normalizeFracAssoc_nonneg_and_sum_le_one`,
  `Papers.arxiv_2310_17872.normalizeFracAssoc_eq_self_of_sum_le_one`,
  `Papers.arxiv_2310_17872.normalizeFracAssoc_sum_eq_one_of_one_lt`,
  `Papers.arxiv_2310_17872.normalizeFracAssoc_extractSdrAssoc`,
  `Papers.arxiv_2310_17872.exists_hungarian_full_assignment`,
  `Papers.arxiv_2310_17872.isFullAssignment_hungarian`,
  `Papers.arxiv_2310_17872.isFeasibleP1_of_isFullAssignment`,
  `Papers.arxiv_2310_17872.isFeasibleP2_of_isFullAssignment`,
  `Papers.arxiv_2310_17872.exists_hungarian_feasibleP2`,
  `Papers.arxiv_2310_17872.exists_hungarian_bipartite_matching`,
  `Papers.arxiv_2310_17872.not_exists_fullAssignment_of_gt`,
  `Papers.arxiv_2310_17872.not_exists_bipartiteMatching_rowSum_eq_one_of_gt`.

## Source correspondence

- Section III-A, Theorem 2 (`\label{prob7}`, constraints
  `\ref{x_constr1_sdr}`–`\ref{S_constr_sdr}`), SDR convexity and lower-bound remark, SDR column
  extraction, row normalization, and Hungarian bipartite matching (`main.tex` lines 305–323 of
  `arXiv:2310.17872v1`).
-/

public section

namespace Papers.arxiv_2310_17872

open scoped Matrix

variable {N M : ℕ}

/-! ### Homogenized SDR Problem `\mathcal{P}_3` (Theorem 2) -/

/-- Interval characterization `t (t - 1) ≤ 0 ↔ 0 ≤ t ∧ t ≤ 1`. -/
theorem real_mul_sub_one_nonpos_iff (t : ℝ) : t * (t - 1) ≤ 0 ↔ 0 ≤ t ∧ t ≤ 1 := by
  constructor
  · intro h
    constructor
    · by_contra ht; push Not at ht; nlinarith
    · by_contra ht; push Not at ht; nlinarith
  · rintro ⟨h0, h1⟩
    exact mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr h1)

/-- Homogenized objective matrix `\mathbf{P}_1` on `Ao1Idx N M ⊕ Unit` representing
`qcqpObjValue P y a Q T` via `Matrix.trace (sdrObjMatP1 P y a T * S)`. -/
noncomputable def sdrObjMatP1 (P : SystemParams N M) (y : ℝ) (a : Allocation N M) (T : ℝ) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix (qcqpObjMatP0 P y a)
    (qcqpObjVecW0 P y a + qcqpObjVecW1 P y a) (y * P.delayWeight * T)

/-- Homogenized matrix `\mathbf{P}_{2, n, m}` for the binary association constraint
`x_{n,m} (x_{n,m} - 1) = 0`. -/
noncomputable def sdrBinaryMatP2 (N M : ℕ) (n : Fin N) (m : Fin M) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix
    (Matrix.of fun i j : Ao1Idx N M ↦
      if i = Sum.inr (n, m) ∧ j = Sum.inr (n, m) then (1 : ℝ) else 0)
    (fun i : Ao1Idx N M ↦ if i = Sum.inr (n, m) then (-1 : ℝ) else 0)
    0

/-- Homogenized matrix `\mathbf{P}_{3, n}` for the user row-sum constraint
`\sum_m x_{n,m} = 1`. -/
noncomputable def sdrRowSumMatP3 (N M : ℕ) (n : Fin N) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix 0
    (fun i : Ao1Idx N M ↦ match i with
      | Sum.inl _ => 0
      | Sum.inr (n', _) => if n' = n then 1 else 0)
    (-1)

/-- Single homogenized matrix `\mathbf{P}_{4, n}` encoding the box constraint `0 ≤ φ_n ≤ 1` via
the quadratic inequality `φ_n (φ_n - 1) ≤ 0`. -/
noncomputable def sdrOffloadMatP4 (N M : ℕ) (n : Fin N) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix
    (Matrix.of fun i j : Ao1Idx N M ↦ if i = Sum.inl n ∧ j = Sum.inl n then (1 : ℝ) else 0)
    (fun i : Ao1Idx N M ↦ if i = Sum.inl n then (-1 : ℝ) else 0)
    0

/-- Homogenized matrix `\mathbf{P}_{5, m}` for the server bandwidth budget constraint. -/
noncomputable def sdrBandwidthMatP5 (P : SystemParams N M) (a : Allocation N M) (m : Fin M) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix 0
    (Sum.elim (fun _ ↦ 0) (serverColVec a.bandwidth m)) (-P.maxBandwidth)

/-- Homogenized matrix `\mathbf{P}_{6, m}` for the server transmit power budget constraint. -/
noncomputable def sdrPowerMatP6 (P : SystemParams N M) (a : Allocation N M) (m : Fin M) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix 0
    (Sum.elim (fun _ ↦ 0) (serverColVec a.serverPower m)) (-P.serverMaxPower m)

/-- Homogenized matrix `\mathbf{P}_{7, m}` for the server GPU frequency budget constraint. -/
noncomputable def sdrFreqMatP7 (P : SystemParams N M) (a : Allocation N M) (m : Fin M) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix 0
    (Sum.elim (fun _ ↦ 0) (serverColVec a.serverFreq m)) (-P.serverMaxFreq m)

/-- Homogenized matrix `\mathbf{P}_{8, n, m}` for the pair delay constraint. -/
noncomputable def sdrDelayMatP8 (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ :=
  Optimization.homogenizeQuadMatrix (qcqpDelayMatT1 P a n m)
    (qcqpDelayVecT2 P a n + qcqpDelayVecT3 P a n m) 0

/-- Feasibility predicate of Semidefinite Relaxation Problem `\mathcal{P}_3` with the seven
trace constraint families `P_2`–`P_8`, normalization `S_{r,r} = 1`, and `S ≽ 0`. -/
def IsFeasibleP3 (P : SystemParams N M) (a : Allocation N M)
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) (T : ℝ) : Prop :=
  (∀ n m, Matrix.trace (sdrBinaryMatP2 N M n m * S) = 0) ∧
  (∀ n, Matrix.trace (sdrRowSumMatP3 N M n * S) = 0) ∧
  (∀ n, Matrix.trace (sdrOffloadMatP4 N M n * S) ≤ 0) ∧
  (∀ m, Matrix.trace (sdrBandwidthMatP5 P a m * S) ≤ 0) ∧
  (∀ m, Matrix.trace (sdrPowerMatP6 P a m * S) ≤ 0) ∧
  (∀ m, Matrix.trace (sdrFreqMatP7 P a m * S) ≤ 0) ∧
  (∀ n m, Matrix.trace (sdrDelayMatP8 P a n m * S) ≤ T) ∧
  S (Sum.inr ()) (Sum.inr ()) = 1 ∧
  S.PosSemidef

lemma isFeasibleP3_iff (P : SystemParams N M) (a : Allocation N M)
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) (T : ℝ) :
    IsFeasibleP3 P a S T ↔
      (∀ n m, Matrix.trace (sdrBinaryMatP2 N M n m * S) = 0) ∧
      (∀ n, Matrix.trace (sdrRowSumMatP3 N M n * S) = 0) ∧
      (∀ n, Matrix.trace (sdrOffloadMatP4 N M n * S) ≤ 0) ∧
      (∀ m, Matrix.trace (sdrBandwidthMatP5 P a m * S) ≤ 0) ∧
      (∀ m, Matrix.trace (sdrPowerMatP6 P a m * S) ≤ 0) ∧
      (∀ m, Matrix.trace (sdrFreqMatP7 P a m * S) ≤ 0) ∧
      (∀ n m, Matrix.trace (sdrDelayMatP8 P a n m * S) ≤ T) ∧
      S (Sum.inr ()) (Sum.inr ()) = 1 ∧
      S.PosSemidef := by rfl

/-- Additive separation of the delay term `y ω_t T` from `Matrix.trace (sdrObjMatP1 P y a T * S)`
whenever the bottom-right homogenization corner equals `1`. -/
theorem trace_sdrObjMatP1_eq (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) (T : ℝ)
    (hcorner : S (Sum.inr ()) (Sum.inr ()) = 1) :
    Matrix.trace (sdrObjMatP1 P y a T * S) =
      Matrix.trace (sdrObjMatP1 P y a 0 * S) + y * P.delayWeight * T := by
  have hdiff : sdrObjMatP1 P y a T - sdrObjMatP1 P y a 0 =
      Matrix.of fun i j : Ao1Idx N M ⊕ Unit ↦
        match i, j with
        | Sum.inr (), Sum.inr () => y * P.delayWeight * T
        | _, _ => 0 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [sdrObjMatP1, Optimization.homogenizeQuadMatrix_inl_inl]
      | inr u => cases u; simp [sdrObjMatP1, Optimization.homogenizeQuadMatrix_inl_inr]
    | inr u =>
      cases u
      cases j with
      | inl j => simp [sdrObjMatP1, Optimization.homogenizeQuadMatrix_inr_inl]
      | inr v => cases v; simp [sdrObjMatP1, Optimization.homogenizeQuadMatrix_inr_inr]
  have htr : Matrix.trace ((sdrObjMatP1 P y a T - sdrObjMatP1 P y a 0) * S) =
      y * P.delayWeight * T := by
    rw [hdiff]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
      hcorner, mul_one]
  rw [Matrix.sub_mul, Matrix.trace_sub] at htr
  linarith

/-- **Theorem 2 (SDR lifting and rank-1 equivalence)**: under the rank-1 homogenization
`S = Optimization.homogenizeGram Q`, `Matrix.trace (P_1 S)` equals `qcqpObjValue P y a Q T`,
and `(S, T)` is feasible for SDR Problem `\mathcal{P}_3` if and only if `(Q, T)` is feasible for
QCQP Problem `\mathcal{P}_2`. -/
theorem theorem2_sdr_lifting_and_rank1_iff (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (Q : Ao1Idx N M → ℝ) (T : ℝ) :
    Matrix.trace (sdrObjMatP1 P y a T * Optimization.homogenizeGram Q) =
      qcqpObjValue P y a Q T ∧
    (IsFeasibleP3 P a (Optimization.homogenizeGram Q) T ↔ IsFeasibleP2 P a Q T) := by
  refine ⟨?_, ?_⟩
  · simp only [sdrObjMatP1, qcqpObjValue_apply,
      Optimization.trace_homogenizeQuadMatrix_mul_homogenizeGram, add_dotProduct]
    ring
  · simp only [isFeasibleP3_iff, isFeasibleP2_iff, sdrBinaryMatP2, sdrRowSumMatP3, sdrOffloadMatP4,
      sdrBandwidthMatP5, sdrPowerMatP6, sdrFreqMatP7, sdrDelayMatP8,
      Optimization.trace_homogenizeQuadMatrix_eq_zero_iff,
      Optimization.trace_homogenizeQuadMatrix_le_iff,
      Optimization.homogenizeGram_corner, Optimization.posSemidef_homogenizeGram, and_true,
      selAssocMat_transpose_mulVec, selOffloadMat_transpose_mulVec, rowSumMat_transpose_mulVec,
      serverColVec_dotProduct_selAssoc, add_dotProduct, ge_iff_le]
    have hbin : ∀ n m,
        ((Q ⬝ᵥ ((Matrix.of fun i j : Ao1Idx N M ↦
          if i = Sum.inr (n, m) ∧ j = Sum.inr (n, m) then (1 : ℝ) else 0) *ᵥ Q)) +
          ((fun i : Ao1Idx N M ↦ if i = Sum.inr (n, m) then (-1 : ℝ) else 0) ⬝ᵥ Q) + 0 = 0) ↔
        Q (Sum.inr (n, m)) * (Q (Sum.inr (n, m)) - 1) = 0 := by
      intro n m
      have hq : (Q ⬝ᵥ ((Matrix.of fun i j : Ao1Idx N M ↦
          if i = Sum.inr (n, m) ∧ j = Sum.inr (n, m) then (1 : ℝ) else 0) *ᵥ Q)) =
          Q (Sum.inr (n, m)) * Q (Sum.inr (n, m)) := by
        simp [dotProduct, Matrix.mulVec, ite_and]
      have hl : ((fun i : Ao1Idx N M ↦ if i = Sum.inr (n, m) then (-1 : ℝ) else 0) ⬝ᵥ Q) =
          -Q (Sum.inr (n, m)) := by simp [dotProduct]
      rw [hq, hl]
      constructor <;> intro h <;>
        linarith [show Q (Sum.inr (n, m)) * (Q (Sum.inr (n, m)) - 1) =
          Q (Sum.inr (n, m)) * Q (Sum.inr (n, m)) - Q (Sum.inr (n, m)) by ring]
    have hrow : ∀ n,
        (Q ⬝ᵥ ((0 : Matrix (Ao1Idx N M) (Ao1Idx N M) ℝ) *ᵥ Q) +
          ((fun i : Ao1Idx N M ↦ match i with
            | Sum.inl _ => 0
            | Sum.inr (n', _) => if n' = n then (1 : ℝ) else 0) ⬝ᵥ Q) + (-1) = 0) ↔
        ∑ m : Fin M, Q (Sum.inr (n, m)) = 1 := by
      intro n
      have h0 : Q ⬝ᵥ ((0 : Matrix (Ao1Idx N M) (Ao1Idx N M) ℝ) *ᵥ Q) = 0 := by
        simp only [Matrix.zero_mulVec, dotProduct_zero]
      have hl : ((fun i : Ao1Idx N M ↦ match i with
          | Sum.inl _ => 0
          | Sum.inr (n', _) => if n' = n then (1 : ℝ) else 0) ⬝ᵥ Q) =
          ∑ m : Fin M, Q (Sum.inr (n, m)) := by
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
          Finset.sum_const_zero, zero_add, ite_mul, one_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by simp
      rw [h0, hl]; constructor <;> intro h <;> linarith
    have hoff : ∀ n,
        ((Q ⬝ᵥ ((Matrix.of fun i j : Ao1Idx N M ↦
          if i = Sum.inl n ∧ j = Sum.inl n then (1 : ℝ) else 0) *ᵥ Q)) +
          ((fun i : Ao1Idx N M ↦ if i = Sum.inl n then (-1 : ℝ) else 0) ⬝ᵥ Q) + 0 ≤ 0) ↔
        0 ≤ Q (Sum.inl n) ∧ Q (Sum.inl n) ≤ 1 := by
      intro n
      have hq : (Q ⬝ᵥ ((Matrix.of fun i j : Ao1Idx N M ↦
          if i = Sum.inl n ∧ j = Sum.inl n then (1 : ℝ) else 0) *ᵥ Q)) =
          Q (Sum.inl n) * Q (Sum.inl n) := by
        simp [dotProduct, Matrix.mulVec, ite_and]
      have hl : ((fun i : Ao1Idx N M ↦ if i = Sum.inl n then (-1 : ℝ) else 0) ⬝ᵥ Q) =
          -Q (Sum.inl n) := by simp [dotProduct]
      rw [hq, hl, ← real_mul_sub_one_nonpos_iff]
      have heq : Q (Sum.inl n) * Q (Sum.inl n) + -Q (Sum.inl n) + 0 =
          Q (Sum.inl n) * (Q (Sum.inl n) - 1) := by ring
      rw [heq]
    have hsrv : ∀ (v : Fin N → Fin M → ℝ) (b : Fin M → ℝ) (m : Fin M),
        (Q ⬝ᵥ ((0 : Matrix (Ao1Idx N M) (Ao1Idx N M) ℝ) *ᵥ Q) +
          (Sum.elim (fun _ ↦ (0 : ℝ)) (serverColVec v m) ⬝ᵥ Q) + (-b m) ≤ 0) ↔
        (∑ n : Fin N, v n m * Q (Sum.inr (n, m))) - b m ≤ 0 := by
      intro v b m
      have h0 : Q ⬝ᵥ ((0 : Matrix (Ao1Idx N M) (Ao1Idx N M) ℝ) *ᵥ Q) = 0 := by
        simp only [Matrix.zero_mulVec, dotProduct_zero]
      have hl : Sum.elim (fun _ ↦ (0 : ℝ)) (serverColVec v m) ⬝ᵥ Q =
          ∑ n : Fin N, v n m * Q (Sum.inr (n, m)) := by
        simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, serverColVec_apply]
      rw [h0, hl]; constructor <;> intro h <;> linarith
    have hdel : ∀ n m,
        ((Q ⬝ᵥ (qcqpDelayMatT1 P a n m *ᵥ Q)) +
          ((qcqpDelayVecT2 P a n ⬝ᵥ Q) + (qcqpDelayVecT3 P a n m ⬝ᵥ Q)) + 0 ≤ T) ↔
        ((Q ⬝ᵥ (qcqpDelayMatT1 P a n m *ᵥ Q)) + (qcqpDelayVecT2 P a n ⬝ᵥ Q) +
          (qcqpDelayVecT3 P a n m ⬝ᵥ Q) ≤ T) := by
      intro n m; constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨c1, c2, c3, c4, c5, c6, c7⟩
      exact ⟨fun p ↦ (hbin p.1 p.2).mp (c1 p.1 p.2), fun n ↦ (hrow n).mp (c2 n),
        fun n ↦ ((hoff n).mp (c3 n)).2, fun n ↦ ((hoff n).mp (c3 n)).1,
        fun m ↦ (hsrv a.bandwidth (fun _ ↦ P.maxBandwidth) m).mp (c4 m),
        fun m ↦ (hsrv a.serverPower P.serverMaxPower m).mp (c5 m),
        fun m ↦ (hsrv a.serverFreq P.serverMaxFreq m).mp (c6 m),
        fun n m ↦ (hdel n m).mp (c7 n m)⟩
    · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
      exact ⟨fun n m ↦ (hbin n m).mpr (c1 (n, m)), fun n ↦ (hrow n).mpr (c2 n),
        fun n ↦ (hoff n).mpr ⟨c4 n, c3 n⟩,
        fun m ↦ (hsrv a.bandwidth (fun _ ↦ P.maxBandwidth) m).mpr (c5 m),
        fun m ↦ (hsrv a.serverPower P.serverMaxPower m).mpr (c6 m),
        fun m ↦ (hsrv a.serverFreq P.serverMaxFreq m).mpr (c7 m),
        fun n m ↦ (hdel n m).mpr (c8 n m)⟩

private lemma vecMulVec_eq_homogenizeGram_div (v : Ao1Idx N M ⊕ Unit → ℝ)
    (hsq : v (Sum.inr ()) ^ 2 = 1) :
    Matrix.vecMulVec v v =
      Optimization.homogenizeGram (fun i ↦ v (Sum.inl i) / v (Sum.inr ())) := by
  have hsne : v (Sum.inr ()) ≠ 0 := by
    intro h0; rw [h0] at hsq; norm_num at hsq
  have hmul : v (Sum.inr ()) * v (Sum.inr ()) = 1 := by simpa [sq] using hsq
  ext a b
  rw [Matrix.vecMulVec_apply, Optimization.homogenizeGram_apply]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [Optimization.homogenizeVec_inl]
      field_simp [hsne]
      rw [hsq, mul_one]
    | inr u =>
      cases u
      simp only [Optimization.homogenizeVec_inl, Optimization.homogenizeVec_inr, mul_one]
      field_simp [hsne]
      rw [hsq, mul_one]
  | inr u =>
    cases u
    cases b with
    | inl j =>
      simp only [Optimization.homogenizeVec_inl, Optimization.homogenizeVec_inr, one_mul]
      field_simp [hsne]
      rw [hsq, one_mul]
    | inr w =>
      cases w
      simp only [Optimization.homogenizeVec_inr, mul_one, hmul]

/-- **Rank-1 PSD converse**: any rank-1 Gram matrix `S = v vᵀ` satisfying the corner
normalization `S_{r,r} = 1` equals `Optimization.homogenizeGram Q` for
`Q i = v (Sum.inl i) / v (Sum.inr ())`. -/
theorem rank1_vecMulVec_eq_homogenizeGram (v : Ao1Idx N M ⊕ Unit → ℝ)
    (hcorner : Matrix.vecMulVec v v (Sum.inr ()) (Sum.inr ()) = 1) :
    ∃ Q : Ao1Idx N M → ℝ, Matrix.vecMulVec v v = Optimization.homogenizeGram Q := by
  have hsq : v (Sum.inr ()) ^ 2 = 1 := by
    simpa [Matrix.vecMulVec_apply, sq] using hcorner
  exact ⟨fun i ↦ v (Sum.inl i) / v (Sum.inr ()), vecMulVec_eq_homogenizeGram_div v hsq⟩

/-- **Theorem 2 (rank-1 `vecMulVec` characterization)**: a rank-1 PSD matrix `v vᵀ` is feasible
for SDR Problem `\mathcal{P}_3` if and only if `v_{r}^2 = 1` and the dehomogenized vector
`Q i = v_i / v_r` is feasible for QCQP Problem `\mathcal{P}_2`. -/
theorem theorem2_sdr_rank1_vecMulVec_iff (P : SystemParams N M) (a : Allocation N M)
    (v : Ao1Idx N M ⊕ Unit → ℝ) (T : ℝ) :
    IsFeasibleP3 P a (Matrix.vecMulVec v v) T ↔
      v (Sum.inr ()) ^ 2 = 1 ∧
        IsFeasibleP2 P a (fun i ↦ v (Sum.inl i) / v (Sum.inr ())) T := by
  constructor
  · intro h
    have hcorner : Matrix.vecMulVec v v (Sum.inr ()) (Sum.inr ()) = 1 :=
      ((isFeasibleP3_iff P a _ T).mp h).2.2.2.2.2.2.2.1
    have hsq : v (Sum.inr ()) ^ 2 = 1 := by
      simpa [Matrix.vecMulVec_apply, sq] using hcorner
    rw [vecMulVec_eq_homogenizeGram_div v hsq] at h
    exact ⟨hsq, (theorem2_sdr_lifting_and_rank1_iff P 0 a _ T).2.mp h⟩
  · rintro ⟨hsq, h2⟩
    rw [vecMulVec_eq_homogenizeGram_div v hsq]
    exact (theorem2_sdr_lifting_and_rank1_iff P 0 a _ T).2.mpr h2

/-- **Theorem 2 (rank-1 `vecMulVec` objective equality)**: for any rank-1 Gram matrix
`S = v vᵀ` satisfying `S_{r,r} = 1`, `Matrix.trace (sdrObjMatP1 P y a T * S)` equals
`qcqpObjValue P y a Q T` for `Q i = v (Sum.inl i) / v (Sum.inr ())`. -/
theorem trace_sdrObjMatP1_vecMulVec_eq (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    {v : Ao1Idx N M ⊕ Unit → ℝ} (hcorner : Matrix.vecMulVec v v (Sum.inr ()) (Sum.inr ()) = 1)
    (T : ℝ) :
    Matrix.trace (sdrObjMatP1 P y a T * Matrix.vecMulVec v v) =
      qcqpObjValue P y a (fun i ↦ v (Sum.inl i) / v (Sum.inr ())) T := by
  have hsq : v (Sum.inr ()) ^ 2 = 1 := by
    simpa [Matrix.vecMulVec_apply, sq] using hcorner
  rw [vecMulVec_eq_homogenizeGram_div v hsq]
  exact (theorem2_sdr_lifting_and_rank1_iff P y a _ T).1

/-! ### Convexity and Lower-Bound Property of SDR `\mathcal{P}_3` -/

private lemma trace_mul_convex_comb {ι : Type*} [Fintype ι]
    (A S₁ S₂ : Matrix ι ι ℝ) (α β : ℝ) :
    Matrix.trace (A * (α • S₁ + β • S₂)) =
      α * Matrix.trace (A * S₁) + β * Matrix.trace (A * S₂) := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- The feasible set of SDR Problem `\mathcal{P}_3` is convex in `(S, T)`. -/
theorem convex_isFeasibleP3 (P : SystemParams N M) (a : Allocation N M) :
    Convex ℝ
      { p : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ × ℝ | IsFeasibleP3 P a p.1 p.2 } := by
  rintro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ α β hα hβ hαβ
  change IsFeasibleP3 P a S₁ T₁ at hp₁
  change IsFeasibleP3 P a S₂ T₂ at hp₂
  change IsFeasibleP3 P a (α • S₁ + β • S₂) (α * T₁ + β * T₂)
  rw [isFeasibleP3_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨h2₁, h3₁, h4₁, h5₁, h6₁, h7₁, h8₁, hc₁, hpsd₁⟩
  rcases hp₂ with ⟨h2₂, h3₂, h4₂, h5₂, h6₂, h7₂, h8₂, hc₂, hpsd₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m; rw [trace_mul_convex_comb, h2₁ n m, h2₂ n m]; ring
  · intro n; rw [trace_mul_convex_comb, h3₁ n, h3₂ n]; ring
  · intro n; rw [trace_mul_convex_comb]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (h4₁ n))
      (mul_nonpos_of_nonneg_of_nonpos hβ (h4₂ n))
  · intro m; rw [trace_mul_convex_comb]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (h5₁ m))
      (mul_nonpos_of_nonneg_of_nonpos hβ (h5₂ m))
  · intro m; rw [trace_mul_convex_comb]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (h6₁ m))
      (mul_nonpos_of_nonneg_of_nonpos hβ (h6₂ m))
  · intro m; rw [trace_mul_convex_comb]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (h7₁ m))
      (mul_nonpos_of_nonneg_of_nonpos hβ (h7₂ m))
  · intro n m; rw [trace_mul_convex_comb]
    exact add_le_add (mul_le_mul_of_nonneg_left (h8₁ n m) hα)
      (mul_le_mul_of_nonneg_left (h8₂ n m) hβ)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hc₁, hc₂]
    linarith
  · exact (hpsd₁.smul hα).add (hpsd₂.smul hβ)

/-- The SDR objective `(S, T) ↦ Tr(P_1(T) S)` is convex (in fact affine) on the feasible set of
`\mathcal{P}_3`. -/
theorem convexOn_sdrObj (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    ConvexOn ℝ
      { p : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ × ℝ | IsFeasibleP3 P a p.1 p.2 }
      (fun p ↦ Matrix.trace (sdrObjMatP1 P y a p.2 * p.1)) := by
  refine ⟨convex_isFeasibleP3 P a, fun p₁ hp₁ p₂ hp₂ α β hα hβ hαβ ↦ ?_⟩
  rcases p₁ with ⟨S₁, T₁⟩; rcases p₂ with ⟨S₂, T₂⟩
  have hc₁ : S₁ (Sum.inr ()) (Sum.inr ()) = 1 :=
    ((isFeasibleP3_iff P a S₁ T₁).mp hp₁).2.2.2.2.2.2.2.1
  have hc₂ : S₂ (Sum.inr ()) (Sum.inr ()) = 1 :=
    ((isFeasibleP3_iff P a S₂ T₂).mp hp₂).2.2.2.2.2.2.2.1
  have hc : (α • S₁ + β • S₂) (Sum.inr ()) (Sum.inr ()) = 1 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hc₁, hc₂]; linarith
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [trace_sdrObjMatP1_eq P y a _ _ hc, trace_sdrObjMatP1_eq P y a S₁ T₁ hc₁,
    trace_sdrObjMatP1_eq P y a S₂ T₂ hc₂, trace_mul_convex_comb]
  exact le_of_eq (by ring)

/-- **SDR lower bound for QCQP `\mathcal{P}_2`**: any minimizer `(S*, T*)` of SDR Problem
`\mathcal{P}_3` lower-bounds the QCQP objective `qcqpObjValue P y a Q T` for every feasible
`(Q, T)`. -/
theorem sdr_lower_bound_qcqp (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    {SStar : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ} {TStar : ℝ}
    (hmin : ∀ S T, IsFeasibleP3 P a S T →
      Matrix.trace (sdrObjMatP1 P y a TStar * SStar) ≤ Matrix.trace (sdrObjMatP1 P y a T * S))
    {Q : Ao1Idx N M → ℝ} {T : ℝ} (hQ : IsFeasibleP2 P a Q T) :
    Matrix.trace (sdrObjMatP1 P y a TStar * SStar) ≤ qcqpObjValue P y a Q T := by
  obtain ⟨hobj, hiff⟩ := theorem2_sdr_lifting_and_rank1_iff P y a Q T
  rw [← hobj]
  exact hmin (Optimization.homogenizeGram Q) T (hiff.mpr hQ)

/-- **SDR lower bound for Problem `\mathcal{P}_1`**: any minimizer `(S*, T*)` of SDR Problem
`\mathcal{P}_3` lower-bounds `problemP1Objective P y (withAo1Vars a φ x T)` for every feasible
`(φ, x, T)`. -/
theorem sdr_lower_bound_p1 (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    {SStar : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ} {TStar : ℝ}
    (hmin : ∀ S T, IsFeasibleP3 P a S T →
      Matrix.trace (sdrObjMatP1 P y a TStar * SStar) ≤ Matrix.trace (sdrObjMatP1 P y a T * S))
    {φ : Fin N → ℝ} {x : Fin N → Fin M → ℝ} {T : ℝ}
    (hfeas : IsFeasibleP1 P (withAo1Vars a φ x T)) :
    Matrix.trace (sdrObjMatP1 P y a TStar * SStar) ≤
      problemP1Objective P y (withAo1Vars a φ x T) := by
  obtain ⟨hobj, hiff⟩ := theorem1_qcqp_bijection P y a (packAo1Vec φ x) T
  simp only [unpackAo1Offload_packAo1Vec, unpackAo1Assoc_packAo1Vec] at hobj hiff
  rw [← hobj]
  exact sdr_lower_bound_qcqp P y a hmin (hiff.mpr hfeas)

/-! ### SDR Continuous Vector Extraction and Fractional Row Normalization -/

/-- Extract the continuous QCQP vector `\mathbf{Q}` from the homogenization column
`S (Sum.inl i) (Sum.inr ())` of an SDR matrix `S` (`main.tex` line 323). -/
def extractSdrVec
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) : Ao1Idx N M → ℝ :=
  fun i ↦ S (Sum.inl i) (Sum.inr ())

/-- Unapplied definitional equation for `extractSdrVec`. -/
lemma extractSdrVec_def
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) :
    extractSdrVec S = fun i ↦ S (Sum.inl i) (Sum.inr ()) := by rfl

/-- Evaluation lemma for `extractSdrVec`. -/
@[simp] lemma extractSdrVec_apply
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) (i : Ao1Idx N M) :
    extractSdrVec S i = S (Sum.inl i) (Sum.inr ()) := by rfl

/-- Extract the continuous fractional association `x_{n,m}` from the homogenization column of an
SDR matrix `S` (`main.tex` line 323). -/
def extractSdrAssoc
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) (n : Fin N) (m : Fin M) : ℝ :=
  extractSdrVec S (Sum.inr (n, m))

/-- Unapplied definitional equation for `extractSdrAssoc`. -/
lemma extractSdrAssoc_def
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) :
    extractSdrAssoc S = fun n m ↦ extractSdrVec S (Sum.inr (n, m)) := by rfl

/-- Evaluation lemma for `extractSdrAssoc`. -/
@[simp] lemma extractSdrAssoc_apply
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) (n : Fin N) (m : Fin M) :
    extractSdrAssoc S n m = S (Sum.inl (Sum.inr (n, m))) (Sum.inr ()) := by rfl

/-- Relating `extractSdrAssoc S` to `unpackAo1Assoc (extractSdrVec S)`. -/
lemma unpackAo1Assoc_extractSdrVec
    (S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ) :
    unpackAo1Assoc (extractSdrVec S) = extractSdrAssoc S := by
  ext n m
  rw [unpackAo1Assoc_apply, extractSdrVec_apply, extractSdrAssoc_apply]

/-- Extracting the continuous vector from a rank-1 Gram matrix `Optimization.homogenizeGram Q`
recovers `Q` exactly (`main.tex` line 323). -/
@[simp] theorem extractSdrVec_homogenizeGram (Q : Ao1Idx N M → ℝ) :
    extractSdrVec (Optimization.homogenizeGram Q) = Q := by
  funext i
  simp [extractSdrVec_apply]

/-- Extracting the association block from `Optimization.homogenizeGram Q` recovers
`unpackAo1Assoc Q`. -/
theorem extractSdrAssoc_homogenizeGram (Q : Ao1Idx N M → ℝ) :
    extractSdrAssoc (Optimization.homogenizeGram Q) = unpackAo1Assoc Q := by
  ext n m
  simp

private lemma trace_homogenizeQuadMatrix_zero_mul {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (c : ℝ) {S : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hsym : ∀ i, S (Sum.inr ()) (Sum.inl i) = S (Sum.inl i) (Sum.inr ())) :
    Matrix.trace (Optimization.homogenizeQuadMatrix 0 w c * S) =
      (∑ i : ι, w i * S (Sum.inl i) (Sum.inr ())) + c * S (Sum.inr ()) (Sum.inr ()) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Optimization.homogenizeQuadMatrix_inl_inl, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Optimization.homogenizeQuadMatrix_inl_inr,
    Optimization.homogenizeQuadMatrix_inr_inl, Optimization.homogenizeQuadMatrix_inr_inr]
  have hsym' :
      ∑ i : ι, (1 / 2 : ℝ) * w i * S (Sum.inr ()) (Sum.inl i) =
      ∑ i : ι, (1 / 2 : ℝ) * w i * S (Sum.inl i) (Sum.inr ()) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hsym i]
  rw [hsym', ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma trace_homogenizeQuadMatrix_diagSub_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) {S : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hsym : S (Sum.inr ()) (Sum.inl k) = S (Sum.inl k) (Sum.inr ())) :
    Matrix.trace (Optimization.homogenizeQuadMatrix
        (Matrix.of fun i j : ι ↦ if i = k ∧ j = k then (1 : ℝ) else 0)
        (fun i : ι ↦ if i = k then (-1 : ℝ) else 0) 0 * S) =
      S (Sum.inl k) (Sum.inl k) - S (Sum.inl k) (Sum.inr ()) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Optimization.homogenizeQuadMatrix_inl_inl, Matrix.of_apply,
    Optimization.homogenizeQuadMatrix_inl_inr, Optimization.homogenizeQuadMatrix_inr_inl,
    Optimization.homogenizeQuadMatrix_inr_inr, zero_mul, add_zero]
  have h1 :
      ∑ i : ι, ((∑ j : ι, (if i = k ∧ j = k then (1 : ℝ) else 0) * S (Sum.inl j) (Sum.inl i)) +
        (1 / 2 : ℝ) * (if i = k then (-1 : ℝ) else 0) * S (Sum.inr ()) (Sum.inl i)) =
      S (Sum.inl k) (Sum.inl k) - (1 / 2 : ℝ) * S (Sum.inl k) (Sum.inr ()) := by
    rw [Finset.sum_add_distrib]
    have hq :
        ∑ i : ι, ∑ j : ι, (if i = k ∧ j = k then (1 : ℝ) else 0) * S (Sum.inl j) (Sum.inl i) =
        S (Sum.inl k) (Sum.inl k) := by
      simp [ite_and]
    have hl :
        ∑ i : ι, (1 / 2 : ℝ) * (if i = k then (-1 : ℝ) else 0) * S (Sum.inr ()) (Sum.inl i) =
        -(1 / 2 : ℝ) * S (Sum.inl k) (Sum.inr ()) := by
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hsym]
      ring
    rw [hq, hl]; ring
  have h2 :
      ∑ j : ι, (1 / 2 : ℝ) * (if j = k then (-1 : ℝ) else 0) * S (Sum.inl j) (Sum.inr ()) =
      -(1 / 2 : ℝ) * S (Sum.inl k) (Sum.inr ()) := by
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [h1, h2]
  ring

private lemma sdr_entry_mem_unitInterval_of_diag_le {ι : Type*}
    {S : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hpsd : S.PosSemidef)
    (hcorner : S (Sum.inr ()) (Sum.inr ()) = 1) (k : ι)
    (hdiag : S (Sum.inl k) (Sum.inl k) ≤ S (Sum.inl k) (Sum.inr ())) :
    0 ≤ S (Sum.inl k) (Sum.inr ()) ∧ S (Sum.inl k) (Sum.inr ()) ≤ 1 := by
  classical
  have hdiag_nn : 0 ≤ S (Sum.inl k) (Sum.inl k) := hpsd.diag_nonneg
  have hsym : S (Sum.inr ()) (Sum.inl k) = S (Sum.inl k) (Sum.inr ()) := by
    simpa only [star_trivial] using hpsd.isHermitian.apply (Sum.inl k) (Sum.inr ())
  let v : ι ⊕ Unit →₀ ℝ := Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr ()) (-1)
  have hv := hpsd.2 v
  let s : Finset (ι ⊕ Unit) := {Sum.inl k, Sum.inr ()}
  have hsub : v.support ⊆ s :=
    Finset.Subset.trans Finsupp.support_add
      (Finset.union_subset
        (Finset.Subset.trans Finsupp.support_single_subset (by simp [s]))
        (Finset.Subset.trans Finsupp.support_single_subset (by simp [s])))
  rw [Finsupp.sum_of_support_subset v hsub _ (fun _ _ ↦ by simp)] at hv
  have hquad :
      (∑ i ∈ s, v.sum fun j xj ↦ star (v i) * S i j * xj) =
        S (Sum.inl k) (Sum.inl k) - S (Sum.inl k) (Sum.inr ()) -
          S (Sum.inr ()) (Sum.inl k) + S (Sum.inr ()) (Sum.inr ()) := by
    rw [Finset.sum_pair Sum.inl_ne_inr]
    rw [Finsupp.sum_of_support_subset v hsub _ (fun _ _ ↦ by simp),
      Finsupp.sum_of_support_subset v hsub _ (fun _ _ ↦ by simp)]
    rw [Finset.sum_pair Sum.inl_ne_inr, Finset.sum_pair Sum.inl_ne_inr]
    simp only [star_trivial, v, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte, add_zero, zero_add]
    ring
  rw [hquad] at hv
  exact ⟨by linarith, by linarith⟩

/-- Every fractional user-server association `extractSdrAssoc S n m` extracted from a feasible
SDR matrix `S` (`IsFeasibleP3 P a S T`) lies in `[0, 1]` (`main.tex` line 323). -/
theorem extractSdrAssoc_mem_unitInterval {P : SystemParams N M} {a : Allocation N M}
    {S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ} {T : ℝ}
    (hS : IsFeasibleP3 P a S T) (n : Fin N) (m : Fin M) :
    0 ≤ extractSdrAssoc S n m ∧ extractSdrAssoc S n m ≤ 1 := by
  rcases (isFeasibleP3_iff P a S T).mp hS with ⟨hbin, _, _, _, _, _, _, hcorner, hpsd⟩
  have hsym : S (Sum.inr ()) (Sum.inl (Sum.inr (n, m))) =
      S (Sum.inl (Sum.inr (n, m))) (Sum.inr ()) := by
    simpa only [star_trivial] using
      hpsd.isHermitian.apply (Sum.inl (Sum.inr (n, m))) (Sum.inr ())
  have htr := trace_homogenizeQuadMatrix_diagSub_mul (Sum.inr (n, m)) hsym
  change Matrix.trace (sdrBinaryMatP2 N M n m * S) = _ at htr
  rw [hbin n m] at htr
  have hdiag : S (Sum.inl (Sum.inr (n, m))) (Sum.inl (Sum.inr (n, m))) ≤
      S (Sum.inl (Sum.inr (n, m))) (Sum.inr ()) := by linarith
  simpa only [extractSdrAssoc_apply] using
    sdr_entry_mem_unitInterval_of_diag_le hpsd hcorner (Sum.inr (n, m)) hdiag

/-- Every local offloading ratio `unpackAo1Offload (extractSdrVec S) n` extracted from a feasible
SDR matrix `S` (`IsFeasibleP3 P a S T`) lies in `[0, 1]`. -/
theorem extractSdrOffload_mem_unitInterval {P : SystemParams N M} {a : Allocation N M}
    {S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ} {T : ℝ}
    (hS : IsFeasibleP3 P a S T) (n : Fin N) :
    0 ≤ unpackAo1Offload (extractSdrVec S) n ∧ unpackAo1Offload (extractSdrVec S) n ≤ 1 := by
  rcases (isFeasibleP3_iff P a S T).mp hS with ⟨_, _, hoff, _, _, _, _, hcorner, hpsd⟩
  have hsym : S (Sum.inr ()) (Sum.inl (Sum.inl n)) =
      S (Sum.inl (Sum.inl n)) (Sum.inr ()) := by
    simpa only [star_trivial] using hpsd.isHermitian.apply (Sum.inl (Sum.inl n)) (Sum.inr ())
  have htr := trace_homogenizeQuadMatrix_diagSub_mul (Sum.inl n) hsym
  change Matrix.trace (sdrOffloadMatP4 N M n * S) = _ at htr
  have hdiag : S (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inl n)) ≤
      S (Sum.inl (Sum.inl n)) (Sum.inr ()) := by linarith [hoff n]
  simpa only [unpackAo1Offload_apply, extractSdrVec_apply] using
    sdr_entry_mem_unitInterval_of_diag_le hpsd hcorner (Sum.inl n) hdiag

/-- For any feasible SDR matrix `S` (`IsFeasibleP3 P a S T`), every user's extracted fractional
association row sums to `1` (`\sum_m extractSdrAssoc S n m = 1`) (`main.tex` line 323). -/
theorem extractSdrAssoc_sum_row_eq_one {P : SystemParams N M} {a : Allocation N M}
    {S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ} {T : ℝ}
    (hS : IsFeasibleP3 P a S T) (n : Fin N) :
    ∑ m : Fin M, extractSdrAssoc S n m = 1 := by
  rcases (isFeasibleP3_iff P a S T).mp hS with ⟨_, hrow, _, _, _, _, _, hcorner, hpsd⟩
  have hsym : ∀ i : Ao1Idx N M, S (Sum.inr ()) (Sum.inl i) = S (Sum.inl i) (Sum.inr ()) :=
    fun i ↦ by simpa only [star_trivial] using hpsd.isHermitian.apply (Sum.inl i) (Sum.inr ())
  have htr := trace_homogenizeQuadMatrix_zero_mul
    (fun i : Ao1Idx N M ↦ match i with
      | Sum.inl _ => 0
      | Sum.inr (n', _) => if n' = n then (1 : ℝ) else 0)
    (-1) hsym
  change Matrix.trace (sdrRowSumMatP3 N M n * S) = _ at htr
  rw [hrow n, hcorner] at htr
  have hsum :
      (∑ i : Ao1Idx N M, (match i with
        | Sum.inl _ => (0 : ℝ)
        | Sum.inr (n', _) => if n' = n then 1 else 0) * S (Sum.inl i) (Sum.inr ())) =
      ∑ m : Fin M, extractSdrAssoc S n m := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero,
      zero_add, ite_mul, one_mul, extractSdrAssoc_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  rw [hsum] at htr
  linarith

/-- Row normalization `x_{n,m} / |\sum_{m'} x_{n,m'}|` when `\sum_{m'} x_{n,m'} > 1`. -/
noncomputable def normalizeFracAssoc (x : Fin N → Fin M → ℝ) (n : Fin N) (m : Fin M) : ℝ :=
  if 1 < ∑ m' : Fin M, x n m' then
    x n m / |∑ m' : Fin M, x n m'|
  else
    x n m

lemma normalizeFracAssoc_def (x : Fin N → Fin M → ℝ) :
    normalizeFracAssoc x = fun n m ↦
      if 1 < ∑ m' : Fin M, x n m' then x n m / |∑ m' : Fin M, x n m'| else x n m := by rfl

@[simp] lemma normalizeFracAssoc_apply (x : Fin N → Fin M → ℝ) (n : Fin N) (m : Fin M) :
    normalizeFracAssoc x n m =
      if 1 < ∑ m' : Fin M, x n m' then x n m / |∑ m' : Fin M, x n m'| else x n m := by rfl

/-- Row normalization preserves nonnegativity and caps every user's row sum at `1`. -/
theorem normalizeFracAssoc_nonneg_and_sum_le_one {x : Fin N → Fin M → ℝ}
    (hx : ∀ n m, 0 ≤ x n m) (n : Fin N) :
    (∀ m, 0 ≤ normalizeFracAssoc x n m) ∧ ∑ m : Fin M, normalizeFracAssoc x n m ≤ 1 := by
  simp only [normalizeFracAssoc_apply]
  split_ifs with hgt
  · have hpos : 0 < ∑ m' : Fin M, x n m' := lt_trans zero_lt_one hgt
    have habs : |∑ m' : Fin M, x n m'| = ∑ m' : Fin M, x n m' := abs_of_pos hpos
    refine ⟨fun m ↦ div_nonneg (hx n m) (abs_nonneg _), ?_⟩
    rw [← Finset.sum_div, habs, div_self (ne_of_gt hpos)]
  · push Not at hgt
    exact ⟨fun m ↦ hx n m, hgt⟩

/-- When every user row already sums to at most `1`, `normalizeFracAssoc` acts as the identity. -/
theorem normalizeFracAssoc_eq_self_of_sum_le_one {x : Fin N → Fin M → ℝ}
    (hsum : ∀ n, ∑ m : Fin M, x n m ≤ 1) :
    normalizeFracAssoc x = x := by
  ext n m
  rw [normalizeFracAssoc_apply, ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (hsum n) hlt).elim]

/-- When a user row has sum strictly exceeding `1`, row normalization scales that row to sum to
`1` (`main.tex` line 323). -/
theorem normalizeFracAssoc_sum_eq_one_of_one_lt {x : Fin N → Fin M → ℝ} (n : Fin N)
    (hgt : 1 < ∑ m' : Fin M, x n m') :
    ∑ m : Fin M, normalizeFracAssoc x n m = 1 := by
  have hpos : 0 < ∑ m' : Fin M, x n m' := lt_trans zero_lt_one hgt
  have habs : |∑ m' : Fin M, x n m'| = ∑ m' : Fin M, x n m' := abs_of_pos hpos
  simp only [normalizeFracAssoc_apply, hgt, ↓reduceIte]
  rw [← Finset.sum_div, habs, div_self (ne_of_gt hpos)]

/-- For any feasible SDR matrix `S` (`IsFeasibleP3 P a S T`), `extractSdrAssoc S` already has row
sums equal to `1`, so `normalizeFracAssoc (extractSdrAssoc S) = extractSdrAssoc S`. -/
theorem normalizeFracAssoc_extractSdrAssoc {P : SystemParams N M} {a : Allocation N M}
    {S : Matrix (Ao1Idx N M ⊕ Unit) (Ao1Idx N M ⊕ Unit) ℝ} {T : ℝ}
    (hS : IsFeasibleP3 P a S T) :
    normalizeFracAssoc (extractSdrAssoc S) = extractSdrAssoc S :=
  normalizeFracAssoc_eq_self_of_sum_le_one fun n ↦
    le_of_eq (extractSdrAssoc_sum_row_eq_one hS n)

/-! ### Hungarian Bipartite Matching and `\mathcal{P}_1` / `\mathcal{P}_2` Feasibility -/

/-- Existence of an optimal full binary user-server assignment `x_♯` via the Hungarian algorithm
whenever `N ≤ M`. -/
theorem exists_hungarian_full_assignment (hle : N ≤ M) (w : Fin N → Fin M → ℝ) :
    ∃ xSharp : Fin N → Fin M → ℝ,
      (∀ n m, xSharp n m = 0 ∨ xSharp n m = 1) ∧
      (∀ n, ∑ m, xSharp n m = 1) ∧
      (∀ m, ∑ n, xSharp n m ≤ 1) ∧
      ∀ ρ : Fin N → Fin M → ℝ, Optimization.IsFullAssignment ρ →
        ∑ n, ∑ m, ρ n m * w n m ≤ ∑ n, ∑ m, xSharp n m * w n m := by
  have hcard : Fintype.card (Fin N) ≤ Fintype.card (Fin M) := by simpa using hle
  obtain ⟨σ, hfull, hmax⟩ := Optimization.exists_isMaxOn_fullAssignment_weight w hcard
  exact ⟨Optimization.assignmentMatrix σ, hfull.zero_or_one, hfull.sum_row_eq_one,
    hfull.sum_col_le_one, hmax⟩

private lemma sum_mul_le_of_isBipartiteMatching {x : Fin N → Fin M → ℝ}
    (hx : Optimization.IsBipartiteMatching x) {f : Fin N → Fin M → ℝ} {B : Fin M → ℝ}
    (hB : ∀ m, 0 ≤ B m) (hf : ∀ n m, f n m ≤ B m) (m : Fin M) :
    ∑ n : Fin N, x n m * f n m ≤ B m := by
  calc
    ∑ n : Fin N, x n m * f n m
        ≤ ∑ n : Fin N, x n m * B m :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hf n m) (hx.nonneg n m)
    _ = (∑ n : Fin N, x n m) * B m := by rw [← Finset.sum_mul]
    _ ≤ 1 * B m := mul_le_mul_of_nonneg_right (hx.sum_col_le_one m) (hB m)
    _ = B m := one_mul (B m)

/-- Any 1-to-1 full assignment `xSharp` (`Optimization.IsFullAssignment xSharp`, which requires
`N ≤ M`) automatically satisfies the server bandwidth, transmit power, and GPU frequency sum
constraints whenever the per-link allocations lie below the nonnegative server budgets (`main.tex`
line 323). -/
theorem isFullAssignment_hungarian {P : SystemParams N M} {a : Allocation N M}
    {xSharp : Fin N → Fin M → ℝ} (hx : Optimization.IsFullAssignment xSharp)
    (hbmax : 0 ≤ P.maxBandwidth) (hpsmax : ∀ m, 0 ≤ P.serverMaxPower m)
    (hfsmax : ∀ m, 0 ≤ P.serverMaxFreq m)
    (hbw : ∀ n m, a.bandwidth n m ≤ P.maxBandwidth)
    (hps : ∀ n m, a.serverPower n m ≤ P.serverMaxPower m)
    (hfs : ∀ n m, a.serverFreq n m ≤ P.serverMaxFreq m) :
    (∀ m, ∑ n, xSharp n m * a.bandwidth n m ≤ P.maxBandwidth) ∧
    (∀ m, ∑ n, xSharp n m * a.serverPower n m ≤ P.serverMaxPower m) ∧
    (∀ m, ∑ n, xSharp n m * a.serverFreq n m ≤ P.serverMaxFreq m) :=
  ⟨fun m ↦ sum_mul_le_of_isBipartiteMatching hx.isBipartiteMatching (fun _ ↦ hbmax) hbw m,
   fun m ↦ sum_mul_le_of_isBipartiteMatching hx.isBipartiteMatching hpsmax hps m,
   fun m ↦ sum_mul_le_of_isBipartiteMatching hx.isBipartiteMatching hfsmax hfs m⟩

/-- Substituting any 1-to-1 full assignment `xSharp` and offloading vector `φ ∈ [0, 1]^N` with
`T = totalDelay P (withAo1Vars a φ xSharp 0)` yields a feasible solution of Problem `\mathcal{P}_1`
whenever per-link server resources satisfy the nonnegative server budgets (`main.tex` line 323). -/
theorem isFeasibleP1_of_isFullAssignment {P : SystemParams N M} {a : Allocation N M}
    {φ : Fin N → ℝ} {xSharp : Fin N → Fin M → ℝ}
    (hx : Optimization.IsFullAssignment xSharp)
    (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1)
    (hbmax : 0 ≤ P.maxBandwidth) (hpsmax : ∀ m, 0 ≤ P.serverMaxPower m)
    (hfsmax : ∀ m, 0 ≤ P.serverMaxFreq m)
    (hbw : ∀ n m, a.bandwidth n m ≤ P.maxBandwidth)
    (hps : ∀ n m, a.serverPower n m ≤ P.serverMaxPower m)
    (hfs : ∀ n m, a.serverFreq n m ≤ P.serverMaxFreq m) :
    let T := totalDelay P (withAo1Vars a φ xSharp 0)
    IsFeasibleP1 P (withAo1Vars a φ xSharp T) := by
  obtain ⟨hb_sum, hp_sum, hf_sum⟩ :=
    isFullAssignment_hungarian hx hbmax hpsmax hfsmax hbw hps hfs
  rw [isFeasibleP1_iff]
  simp only [withAo1Vars_assoc, withAo1Vars_offload, withAo1Vars_bandwidth,
    withAo1Vars_serverPower, withAo1Vars_serverFreq, withAo1Vars_delayAux]
  refine ⟨fun n m ↦ (binary_iff_mul_sub_one_eq_zero _).mp (hx.zero_or_one n m),
    hx.sum_row_eq_one, fun n ↦ (hφ n).2, fun n ↦ (hφ n).1, ?_, ?_, ?_, ?_⟩
  · intro m; simpa only [mul_comm (a.bandwidth _ m)] using hb_sum m
  · intro m; simpa only [mul_comm (a.serverPower _ m)] using hp_sum m
  · intro m; simpa only [mul_comm (a.serverFreq _ m)] using hf_sum m
  · intro n m
    have hdel :
        pairDelay P (withAo1Vars a φ xSharp (totalDelay P (withAo1Vars a φ xSharp 0))) n m =
        pairDelay P (withAo1Vars a φ xSharp 0) n m := by
      simp only [pairDelay_apply, serverTime_apply, userTime_apply, timeT1_apply, timeT2_apply,
        timeT3_apply, timeT4_apply, withAo1Vars_assoc, withAo1Vars_offload, withAo1Vars_userFreq,
        withAo1Vars_serverFreq, uplinkRate_withAo1Vars, downlinkRate_withAo1Vars]
    rw [hdel]
    exact pairDelay_le_totalDelay P (withAo1Vars a φ xSharp 0) n m

/-- Substituting any 1-to-1 full assignment `xSharp` and offloading vector `φ ∈ [0, 1]^N` with
`T = totalDelay P (withAo1Vars a φ xSharp 0)` yields a feasible solution of QCQP Problem
`\mathcal{P}_2` (`main.tex` line 323). -/
theorem isFeasibleP2_of_isFullAssignment {P : SystemParams N M} {a : Allocation N M}
    {φ : Fin N → ℝ} {xSharp : Fin N → Fin M → ℝ}
    (hx : Optimization.IsFullAssignment xSharp)
    (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1)
    (hbmax : 0 ≤ P.maxBandwidth) (hpsmax : ∀ m, 0 ≤ P.serverMaxPower m)
    (hfsmax : ∀ m, 0 ≤ P.serverMaxFreq m)
    (hbw : ∀ n m, a.bandwidth n m ≤ P.maxBandwidth)
    (hps : ∀ n m, a.serverPower n m ≤ P.serverMaxPower m)
    (hfs : ∀ n m, a.serverFreq n m ≤ P.serverMaxFreq m) :
    let T := totalDelay P (withAo1Vars a φ xSharp 0)
    IsFeasibleP2 P a (packAo1Vec φ xSharp) T := by
  intro T
  have h1 := isFeasibleP1_of_isFullAssignment hx hφ hbmax hpsmax hfsmax hbw hps hfs
  have hbij := (theorem1_qcqp_bijection P 0 a (packAo1Vec φ xSharp) T).2
  rw [unpackAo1Offload_packAo1Vec, unpackAo1Assoc_packAo1Vec] at hbij
  exact hbij.mpr h1

/-- When `N ≤ M` and per-link server resources satisfy the nonnegative server budgets, the
Hungarian algorithm yields an optimal full 1-to-1 assignment `xSharp` that is feasible for both
Problem `\mathcal{P}_1` and QCQP Problem `\mathcal{P}_2` (`main.tex` line 323). -/
theorem exists_hungarian_feasibleP2 (hle : N ≤ M) (w : Fin N → Fin M → ℝ)
    {P : SystemParams N M} {a : Allocation N M} {φ : Fin N → ℝ}
    (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1)
    (hbmax : 0 ≤ P.maxBandwidth) (hpsmax : ∀ m, 0 ≤ P.serverMaxPower m)
    (hfsmax : ∀ m, 0 ≤ P.serverMaxFreq m)
    (hbw : ∀ n m, a.bandwidth n m ≤ P.maxBandwidth)
    (hps : ∀ n m, a.serverPower n m ≤ P.serverMaxPower m)
    (hfs : ∀ n m, a.serverFreq n m ≤ P.serverMaxFreq m) :
    ∃ xSharp : Fin N → Fin M → ℝ,
      Optimization.IsFullAssignment xSharp ∧
      IsFeasibleP1 P (withAo1Vars a φ xSharp (totalDelay P (withAo1Vars a φ xSharp 0))) ∧
      IsFeasibleP2 P a (packAo1Vec φ xSharp) (totalDelay P (withAo1Vars a φ xSharp 0)) ∧
      ∀ ρ : Fin N → Fin M → ℝ, Optimization.IsFullAssignment ρ →
        ∑ n, ∑ m, ρ n m * w n m ≤ ∑ n, ∑ m, xSharp n m * w n m := by
  obtain ⟨xSharp, hx01, hxrow, hxcol, hmax⟩ := exists_hungarian_full_assignment hle w
  have hx : Optimization.IsFullAssignment xSharp :=
    (Optimization.isFullAssignment_iff).mpr ⟨hx01, hxcol, hxrow⟩
  exact ⟨xSharp, hx,
    isFeasibleP1_of_isFullAssignment hx hφ hbmax hpsmax hfsmax hbw hps hfs,
    isFeasibleP2_of_isFullAssignment hx hφ hbmax hpsmax hfsmax hbw hps hfs,
    hmax⟩

/-- Existence of a maximum-weight bipartite matching via the Hungarian algorithm for arbitrary
dimensions `N, M : ℕ` and nonnegative weights `w`. -/
theorem exists_hungarian_bipartite_matching {w : Fin N → Fin M → ℝ} (hw : ∀ n m, 0 ≤ w n m) :
    ∃ xSharp : Fin N → Fin M → ℝ,
      Optimization.IsBipartiteMatching xSharp ∧
      ∀ ρ : Fin N → Fin M → ℝ, Optimization.IsBipartiteMatching ρ →
        ∑ n, ∑ m, ρ n m * w n m ≤ ∑ n, ∑ m, xSharp n m * w n m := by
  rcases le_total N M with hle | hge
  · have hcard : Fintype.card (Fin N) ≤ Fintype.card (Fin M) := by simpa using hle
    obtain ⟨σ, hmatch, hmax⟩ := Optimization.exists_isMaxOn_matching_weight_of_nonneg hcard hw
    exact ⟨Optimization.assignmentMatrix σ, hmatch, hmax⟩
  · have hcard : Fintype.card (Fin M) ≤ Fintype.card (Fin N) := by simpa using hge
    let wT : Fin M → Fin N → ℝ := fun m n ↦ w n m
    have hwT : ∀ m n, 0 ≤ wT m n := fun m n ↦ hw n m
    obtain ⟨σ, hmatchT, hmaxT⟩ := Optimization.exists_isMaxOn_matching_weight_of_nonneg hcard hwT
    refine ⟨fun n m ↦ Optimization.assignmentMatrix σ m n, ?_, ?_⟩
    · rw [Optimization.isBipartiteMatching_iff]
      exact ⟨fun n m ↦ hmatchT.zero_or_one m n, fun m ↦ hmatchT.sum_row_le_one m,
        fun n ↦ hmatchT.sum_col_le_one n⟩
    · intro ρ hρ
      have hρT : Optimization.IsBipartiteMatching (fun m n ↦ ρ n m) := by
        rw [Optimization.isBipartiteMatching_iff]
        exact ⟨fun m n ↦ hρ.zero_or_one n m, fun n ↦ hρ.sum_row_le_one n,
          fun m ↦ hρ.sum_col_le_one m⟩
      have hle' := hmaxT (fun m n ↦ ρ n m) hρT
      calc ∑ n, ∑ m, ρ n m * w n m
          = ∑ m, ∑ n, ρ n m * wT m n := Finset.sum_comm
        _ ≤ ∑ m, ∑ n, Optimization.assignmentMatrix σ m n * wT m n := hle'
        _ = ∑ n, ∑ m, Optimization.assignmentMatrix σ m n * w n m := Finset.sum_comm

/-- Impossibility of a full 1-to-1 user-server assignment when there are strictly more users than
servers (`M < N`). -/
theorem not_exists_fullAssignment_of_gt (hgt : M < N) :
    ¬ ∃ ρ : Fin N → Fin M → ℝ, Optimization.IsFullAssignment ρ := by
  rintro ⟨ρ, hρ⟩
  exact Optimization.not_isFullAssignment_of_card_lt (by simpa using hgt) ρ hρ

/-- When `M < N`, no bipartite matching `ρ` (`Optimization.IsBipartiteMatching ρ`) can assign
every user to a server (`∀ n, ∑ m, ρ n m = 1`). -/
theorem not_exists_bipartiteMatching_rowSum_eq_one_of_gt (hgt : M < N) :
    ¬ ∃ ρ : Fin N → Fin M → ℝ,
      Optimization.IsBipartiteMatching ρ ∧ ∀ n, ∑ m, ρ n m = 1 := by
  rintro ⟨ρ, hmatch, hrow⟩
  have hfull : Optimization.IsFullAssignment ρ := by
    rw [Optimization.isFullAssignment_iff]
    exact ⟨hmatch.zero_or_one, hmatch.sum_col_le_one, hrow⟩
  exact not_exists_fullAssignment_of_gt hgt ⟨ρ, hfull⟩

end Papers.arxiv_2310_17872
