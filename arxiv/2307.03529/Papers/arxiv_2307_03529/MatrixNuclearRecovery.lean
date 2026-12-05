module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2307_03529.MatrixRIP

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Recht–Fazel–Parrilo Nuclear-Norm Stability and Theorem 4.1 (`thm:iso`)

Proves trace/nuclear-norm duality (`frobenius_inner_le_spectralOpNorm_mul_nuclearNorm`),
block-diagonal pinching, rank-`3r` SVD tail splitting, the stability inequality
`nuclearNorm_stability_of_isMatRIP`, and Theorem 4.1 (`thm_iso`) of Ying Feng and David P. Woodruff,
*"Improved Algorithms for White-Box Adversarial Streams"* (`arXiv:2307.03529`), under standard
Lean axioms.
-/

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD
open scoped NNReal ENNReal BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2307_03529

public section

/-! ### Part 2: Deterministic Recht–Fazel–Parrilo Stability and Theorem 4.1 (`thm:iso`) -/

section DeterministicRFP

open scoped Matrix.Norms.Frobenius

/-- An orthogonal real matrix satisfies `U * Uᵀ = 1`. -/
theorem matrix_unitary_mul_transpose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp U.property)

/-- An orthogonal real matrix satisfies `Uᵀ * U = 1`. -/
theorem matrix_transpose_mul_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp U.property)

private theorem frobenius_inner_unitary_mul_mul_unitary {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪(U : Matrix (Fin n) (Fin n) ℝ) * A * (V : Matrix (Fin n) (Fin n) ℝ),
      (U : Matrix (Fin n) (Fin n) ℝ) * B * (V : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  calc ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Aᵀ * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * B * (V : Matrix (Fin n) (Fin n) ℝ))).trace
      = ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Aᵀ *
          (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)) * B)) *
          (V : Matrix (Fin n) (Fin n) ℝ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Aᵀ * B) * (V : Matrix (Fin n) (Fin n) ℝ)).trace := by
          rw [matrix_transpose_mul_unitary U, Matrix.one_mul]
    _ = ((Aᵀ * B) * ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (Aᵀ * B).trace := by
          rw [matrix_unitary_mul_transpose V, Matrix.mul_one]

private theorem frobenius_norm_unitary_mul_mul_unitary {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖(U : Matrix (Fin n) (Fin n) ℝ) * A * (V : Matrix (Fin n) (Fin n) ℝ)‖ = ‖A‖ := by
  rw [← schattenNorm_two_eq_frobenius_norm, ← schattenNorm_two_eq_frobenius_norm]
  exact schattenNorm_unitary_mul_mul_unitary 2 A U V

private theorem abs_apply_le_spectralOpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ spectralOpNorm M := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have happly : (Matrix.toEuclideanLin M ej) i = M i j := by
    change (∑ k : Fin n, M i k * Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) k) = M i j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 : |M i j| ≤ ‖Matrix.toEuclideanLin M ej‖ := by
    rw [← happly, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (Matrix.toEuclideanLin M ej) i
  have h2 := norm_toEuclideanLin_le_spectralOpNorm_mul M ej
  rw [hej_norm, mul_one] at h2
  exact h1.trans h2

/-- **Trace–nuclear-norm duality**: `⟪W, A⟫_ℝ ≤ spectralOpNorm W * nuclearNorm A`. -/
theorem frobenius_inner_le_spectralOpNorm_mul_nuclearNorm {n : ℕ}
    (W A : Matrix (Fin n) (Fin n) ℝ) :
    ⟪W, A⟫_ℝ ≤ spectralOpNorm W * nuclearNorm A := by
  obtain ⟨U, V, hSVD⟩ := exists_svd_factorization A
  let D : Matrix (Fin n) (Fin n) ℝ := rectDiag n n (singVal A)
  have hV_star : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ =
      ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
    ((Unitary.coe_star (U := V)).trans (Matrix.star_eq_conjTranspose _)).symm
  let W' : Matrix (Fin n) (Fin n) ℝ :=
    ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * W *
      (V : Matrix (Fin n) (Fin n) ℝ)
  have hW_eq : W = (U : Matrix (Fin n) (Fin n) ℝ) * W' *
      ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [W', Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    calc W = 1 * W * 1 := by simp
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) * W *
            ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            rw [matrix_unitary_mul_transpose U, matrix_unitary_mul_transpose V]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hinner : ⟪W, A⟫_ℝ = ⟪W', D⟫_ℝ := by
    conv_lhs => rw [hW_eq, hSVD, hV_star]
    exact frobenius_inner_unitary_mul_mul_unitary U (star V) W' D
  have hW'_spec : spectralOpNorm W' = spectralOpNorm W :=
    spectralOpNorm_unitary_mul_mul_unitary W (star U) V
  rw [hinner, Matrix.frobenius_real_inner_eq_sum_mul]
  have hdiag : ∑ i : Fin n, ∑ j : Fin n, W' i j * D i j =
      ∑ i : Fin n, W' i i * singVal A ⟨i.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [D, rectDiag_apply, ↓reduceDIte]
    · intro j _ hji
      dsimp only [D]
      rw [rectDiag_apply_of_ne (h := fun h ↦ hji (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdiag, ← hW'_spec, nuclearNorm_def, Finset.mul_sum]
  rw [← Fintype.sum_equiv (finCongr (Nat.min_self n).symm)
    (fun i : Fin n ↦ spectralOpNorm W' * singVal A ⟨i.val, by omega⟩)
    (fun k : Fin (min n n) ↦ spectralOpNorm W' * singVal A k) (fun _ ↦ rfl)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : W' i i ≤ spectralOpNorm W' :=
    (le_abs_self _).trans (abs_apply_le_spectralOpNorm W' i i)
  exact mul_le_mul_of_nonneg_right hle (singVal_nonneg A _)

/-- Every orthogonal real matrix has spectral operator norm at most `1`. -/
theorem spectralOpNorm_unitary_le_one {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    spectralOpNorm (U : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hUtU : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hmul : Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)ᴴ
      (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) = x := by
    ext i
    have : ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ
        ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp)) i = x.ofLp i := by
      rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    exact this
  have hsq : ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul]
  change ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x), norm_nonneg x]

/-- Cauchy–Schwarz bound `‖M‖_* ≤ √s · ‖M‖_F` for matrices of rank at most `s`. -/
theorem nuclearNorm_le_sqrt_rank_mul_frobenius {n s : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hr : M.rank ≤ s) :
    nuclearNorm M ≤ Real.sqrt s * ‖M‖ := by
  let S : Finset (Fin (min n n)) := Finset.univ.filter fun k ↦ (k : ℕ) < s
  have hcard : S.card ≤ s := by
    have hsub : S.image Fin.val ⊆ Finset.range s := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range s)
  have hsum_eq : nuclearNorm M = ∑ k ∈ S, singVal M k := by
    rw [nuclearNorm_def]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
    have hge : s ≤ (k : ℕ) := by simpa [S] using hk
    exact (singVal_eq_zero_iff_rank_le M k).mpr (hr.trans hge)
  rw [hsum_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun k ↦ singVal M k)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq_le : ∑ k ∈ S, singVal M k ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [← sum_sq_singVal_eq_frobenius_norm_sq M]
    exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
  have hcard_le : (S.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcard
  have hsq_all : (∑ k ∈ S, singVal M k) ^ 2 ≤ (Real.sqrt s * ‖M‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
    exact hcs.trans (mul_le_mul hcard_le hsq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Nat.cast_nonneg s))
  nlinarith [Finset.sum_nonneg (s := S) fun k _ ↦ singVal_nonneg M k,
    mul_nonneg (Real.sqrt_nonneg s) (norm_nonneg M)]

/-- The Frobenius norm is bounded above by the nuclear norm. -/
theorem frobenius_norm_le_nuclearNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ nuclearNorm M := by
  have hsq : ‖M‖ ^ 2 ≤ (nuclearNorm M) ^ 2 := by
    rw [← sum_sq_singVal_eq_frobenius_norm_sq M, nuclearNorm_def]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ singVal_nonneg M k
  nlinarith [norm_nonneg M, nuclearNorm_nonneg M]

private theorem rank_add_le_of_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_unitary_mul_mul_unitary {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * A * (V : Matrix (Fin n) (Fin n) ℝ)).rank = A.rank := by
  simp only [rank_eq_card_pos_singVal, singVal_unitary_mul_mul_unitary]

/-- A matrix whose nonzero rows are contained in `S` has rank at most `S.card`. -/
theorem rank_le_card_nonzero_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (h : ∀ i ∉ S, ∀ j, M i j = 0) : M.rank ≤ S.card := by
  have hsub : LinearMap.range M.mulVecLin ≤
      Submodule.span ℝ (Set.image (fun i : Fin n ↦ Pi.single i (1 : ℝ)) (S : Set _)) := by
    rintro _ ⟨x, rfl⟩
    have hexp : M.mulVecLin x =
        ∑ i ∈ S, (M.mulVecLin x i) • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ S
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · intro hnot; exact absurd hi hnot
      · have h0 : M.mulVecLin x i = 0 := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [h i hi j, zero_mul]
        rw [h0]
        symm
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hki : k ≠ i := fun heq ↦ hi (heq ▸ hk)
          simp [hki.symm]
    rw [hexp]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  rw [Matrix.rank]
  exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans (by
    rw [Set.toFinset_image, Finset.toFinset_coe]; exact Finset.card_image_le))

private theorem rank_le_card_nonzero_cols {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (h : ∀ j ∉ S, ∀ i, M i j = 0) : M.rank ≤ S.card := by
  rw [← Matrix.rank_transpose]
  exact rank_le_card_nonzero_rows Mᵀ S fun j hj i ↦ h j hj i

/-- Embed an `(n - r) × (n - r)` matrix into the bottom-right `(≥ r) × (≥ r)` block of an
`n × n` matrix. -/
private def embedBottomRight {n r : ℕ} (hr : r ≤ n) (B : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : r ≤ i.val ∧ r ≤ j.val then B ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩ else 0

/-- Block-diagonal orthogonal lift `diag(I_r, Q)` into `Matrix.unitaryGroup (Fin n) ℝ`. -/
private def liftUnitary {n r : ℕ} (hr : r ≤ n) (Q : Matrix.unitaryGroup (Fin (n - r)) ℝ) :
    Matrix.unitaryGroup (Fin n) ℝ :=
  ⟨Matrix.of fun i j ↦
      if hi : i.val < r then if i = j then 1 else 0
      else if hj : j.val < r then 0
      else (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩,
    by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have hQ := matrix_unitary_mul_transpose Q
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases hi : i.val < r
      · by_cases hj : j.val < r
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j <;> simp [hi, hj, hij, eq_comm]
          · intro k _ hki; simp [hi, hki.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k.val < r
          · simp [hi, hj, hk]
          · have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
            simp [hi, hne]
      · by_cases hj : j.val < r
        · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k.val < r
          · simp [hi, hj, hk]
          · have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
            simp [hi, hj, hne]
        · have hsub : ∑ k : Fin n,
              (if hi' : i.val < r then if i = k then (1 : ℝ) else 0
                else if hk : k.val < r then 0
                else (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                  ⟨i.val - r, by omega⟩ ⟨k.val - r, by omega⟩) *
              (if hj' : j.val < r then if j = k then 1 else 0
                else if hk : k.val < r then 0
                else (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                  ⟨j.val - r, by omega⟩ ⟨k.val - r, by omega⟩) =
              ∑ t : Fin (n - r),
                (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) ⟨i.val - r, by omega⟩ t *
                (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) ⟨j.val - r, by omega⟩ t := by
            trans ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.val < r),
                (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                  ⟨i.val - r, by omega⟩ ⟨k.val - r, by omega⟩ *
                (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                  ⟨j.val - r, by omega⟩ ⟨k.val - r, by omega⟩
            · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ ¬ k.val < r)]
              have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ ¬ k.val < r),
                  (if hi' : i.val < r then if i = k then (1 : ℝ) else 0
                    else if hk : k.val < r then 0
                    else (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                      ⟨i.val - r, by omega⟩ ⟨k.val - r, by omega⟩) *
                  (if hj' : j.val < r then if j = k then 1 else 0
                    else if hk : k.val < r then 0
                    else (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                      ⟨j.val - r, by omega⟩ ⟨k.val - r, by omega⟩) = 0 :=
                Finset.sum_eq_zero fun k hk ↦ by
                  have hlt : k.val < r := by simpa using hk
                  simp [hi, hlt]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hge : ¬ k.val < r := (Finset.mem_filter.mp hk).2
              simp [hi, hj, hge]
            · refine Finset.sum_bij (fun k hk ↦ ⟨k.val - r, by
                  have := (Finset.mem_filter.mp hk).2; omega⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun a ha b hb h ↦ by
                  have ha' := (Finset.mem_filter.mp ha).2
                  have hb' := (Finset.mem_filter.mp hb).2
                  exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
                (fun t _ ↦ ⟨⟨t.val + r, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩) (fun _ _ ↦ rfl)
          rw [hsub]
          have hQij := congrFun (congrFun hQ ⟨i.val - r, by omega⟩) ⟨j.val - r, by omega⟩
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hQij
          rw [hQij]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val - r, by omega⟩ : Fin (n - r)) ≠ ⟨j.val - r, by omega⟩ := fun h ↦
              hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            simp [hij, hne]⟩

private theorem embedBottomRight_mul_unitary {n r : ℕ} (hr : r ≤ n)
    (U₂ V₂ : Matrix.unitaryGroup (Fin (n - r)) ℝ) (B : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) :
    embedBottomRight hr ((U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) * B *
        (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)ᵀ) =
      (liftUnitary hr U₂ : Matrix (Fin n) (Fin n) ℝ) * embedBottomRight hr B *
        (liftUnitary hr V₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  ext i j
  simp only [embedBottomRight, liftUnitary, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  by_cases hi : r ≤ i.val
  · by_cases hj : r ≤ j.val
    · have hi' : ¬ i.val < r := by omega
      have hj' : ¬ j.val < r := by omega
      simp only [hi, hj, and_self, ↓reduceDIte, hi', hj']
      have hinner : ∀ k : Fin n,
          (∑ l : Fin n,
            (if hl : l.val < r then (0 : ℝ) else
              (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                ⟨i.val - r, by omega⟩ ⟨l.val - r, by omega⟩) *
            (if h : r ≤ l.val ∧ r ≤ k.val then B ⟨l.val - r, by omega⟩ ⟨k.val - r, by omega⟩
              else 0)) =
          if hk : r ≤ k.val then
            ∑ l : Fin (n - r),
              (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) ⟨i.val - r, by omega⟩ l *
                B l ⟨k.val - r, by omega⟩
          else 0 := by
        intro k
        by_cases hk : r ≤ k.val
        · simp only [hk, ↓reduceDIte]
          trans ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ r ≤ l.val),
              (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                ⟨i.val - r, by omega⟩ ⟨l.val - r, by omega⟩ *
              B ⟨l.val - r, by omega⟩ ⟨k.val - r, by omega⟩
          · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ r ≤ l.val),
              add_comm, Finset.sum_eq_zero (fun l hl ↦ by
                have hlt : l.val < r := by have := (Finset.mem_filter.mp hl).2; omega
                simp [hlt]), zero_add]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hge : r ≤ l.val := (Finset.mem_filter.mp hl).2
            have hnl : ¬ l.val < r := by omega
            simp [hge, hnl]
          · refine Finset.sum_bij (fun l hl ↦ ⟨l.val - r, by
                have := (Finset.mem_filter.mp hl).2; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb h ↦ by
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
              (fun t _ ↦ ⟨⟨t.val + r, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩) (fun _ _ ↦ rfl)
        · simp only [hk, ↓reduceDIte]
          exact Finset.sum_eq_zero fun l _ ↦ by simp
      simp_rw [hinner]
      trans ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ k.val),
          (∑ l : Fin (n - r),
            (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) ⟨i.val - r, by omega⟩ l *
              B l ⟨k.val - r, by omega⟩) *
          (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
            ⟨j.val - r, by omega⟩ ⟨k.val - r, by omega⟩
      · symm
        refine Finset.sum_bij (fun k hk ↦ ⟨k.val - r, by
            have := (Finset.mem_filter.mp hk).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          (fun t _ ↦ ⟨⟨t.val + r, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩) (fun _ _ ↦ rfl)
      · symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ r ≤ k.val)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ r ≤ k.val),
            (if hk : r ≤ k.val then
                ∑ l : Fin (n - r),
                  (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) ⟨i.val - r, by omega⟩ l *
                    B l ⟨k.val - r, by omega⟩
              else 0) *
            (if hk : k.val < r then 0
              else (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                ⟨j.val - r, by omega⟩ ⟨k.val - r, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hlt : ¬ r ≤ k.val := (Finset.mem_filter.mp hk).2
            simp [hlt]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hge : r ≤ k.val := (Finset.mem_filter.mp hk).2
        have hnl : ¬ k.val < r := by omega
        simp [hge, hnl]
    · have hj' : j.val < r := by omega
      simp only [hi, hj, and_false, ↓reduceDIte, hj']
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        have hsum0 : ∑ l : Fin n,
            (if hi' : i.val < r then if i = l then (1 : ℝ) else 0
              else if hl : l.val < r then 0
              else (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                ⟨i.val - r, by omega⟩ ⟨l.val - r, by omega⟩) *
            (if h : r ≤ l.val ∧ r ≤ j.val then B ⟨l.val - r, by omega⟩ ⟨j.val - r, by omega⟩
              else 0) = 0 := Finset.sum_eq_zero fun l _ ↦ by simp [hj]
        rw [hsum0, zero_mul]
      · simp [hjk]
  · have hi' : i.val < r := by omega
    simp only [hi, false_and, ↓reduceDIte, hi']
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsum0 : ∑ l : Fin n,
        (if i = l then (1 : ℝ) else 0) *
        (if h : r ≤ l.val ∧ r ≤ k.val then B ⟨l.val - r, by omega⟩ ⟨k.val - r, by omega⟩
          else 0) = 0 := Finset.sum_eq_zero fun l _ ↦ by
      by_cases hil : i = l
      · subst hil; simp [hi]
      · simp [hil]
    rw [hsum0, zero_mul]

/-- **Deterministic Recht–Fazel–Parrilo nuclear-norm stability**:
under `IsMatRIP A (min (5 * r) n) (1 / 11)` with `1 ≤ r`, any `X₀` of rank `≤ r` and any `X`
satisfy `‖X - X₀‖_F ≤ 22 * ‖𝒜(X - X₀)‖₂ + 25 * max 0 (‖X‖_* - ‖X₀‖_*)`. -/
theorem nuclearNorm_stability_of_isMatRIP {α n r : ℕ} (hr1 : 1 ≤ r)
    {A : Fin α → Matrix (Fin n) (Fin n) ℝ}
    (hRIP : IsMatRIP A (min (5 * r) n) (1 / 11))
    {X₀ X : Matrix (Fin n) (Fin n) ℝ} (hX₀ : X₀.rank ≤ r) :
    ‖X - X₀‖ ≤
      22 * ‖WithLp.toLp 2 (matSensingOp A (X - X₀))‖ +
        25 * max 0 (nuclearNorm X - nuclearNorm X₀) := by
  let H : Matrix (Fin n) (Fin n) ℝ := X - X₀
  let Δ : ℝ := max 0 (nuclearNorm X - nuclearNorm X₀)
  have hΔ_nn : 0 ≤ Δ := le_max_left _ _
  have hop_nn : 0 ≤ ‖WithLp.toLp 2 (matSensingOp A H)‖ := norm_nonneg _
  by_cases h5r : n ≤ 5 * r
  · have hmin : min (5 * r) n = n := Nat.min_eq_right h5r
    have hHrank : H.rank ≤ min (5 * r) n := by
      rw [hmin, Matrix.rank]
      simpa using Submodule.finrank_le (LinearMap.range H.mulVecLin)
    have hlow := (hRIP.2 H hHrank).1
    have hsq : ‖H‖ ^ 2 ≤ (22 * ‖WithLp.toLp 2 (matSensingOp A H)‖) ^ 2 := by nlinarith
    have hH_le : ‖H‖ ≤ 22 * ‖WithLp.toLp 2 (matSensingOp A H)‖ := by nlinarith [norm_nonneg H]
    linarith
  · push Not at h5r
    have hrn : r ≤ n := by omega
    have hmin : min (5 * r) n = 5 * r := Nat.min_eq_left (by omega)
    obtain ⟨U, V, hSVD⟩ := exists_svd_factorization X₀
    let S₀ : Matrix (Fin n) (Fin n) ℝ := rectDiag n n (singVal X₀)
    have hV_star : (V : Matrix (Fin n) (Fin n) ℝ)ᴴ =
        ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
      ((Unitary.coe_star (U := V)).trans (Matrix.star_eq_conjTranspose _)).symm
    let Htilde : Matrix (Fin n) (Fin n) ℝ :=
      ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * H *
        (V : Matrix (Fin n) (Fin n) ℝ)
    let B : Matrix (Fin (n - r)) (Fin (n - r)) ℝ :=
      Matrix.of fun i j ↦ Htilde ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩
    let Htilde_c : Matrix (Fin n) (Fin n) ℝ := embedBottomRight hrn B
    let Htilde₀ : Matrix (Fin n) (Fin n) ℝ := Htilde - Htilde_c
    obtain ⟨U₂, V₂, hSVD_B⟩ := exists_svd_factorization B
    let σB : Fin (n - r) → ℝ := fun k ↦ singVal B ⟨k.val, by omega⟩
    let D₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ := rectDiag (n - r) (n - r) (singVal B)
    have hB_eq : B = (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) * D₂ *
        (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)ᵀ := by
      simpa [D₂, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
        hSVD_B
    let H₀ : Matrix (Fin n) (Fin n) ℝ :=
      (U : Matrix (Fin n) (Fin n) ℝ) * Htilde₀ *
        ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    let H_c : Matrix (Fin n) (Fin n) ℝ :=
      (U : Matrix (Fin n) (Fin n) ℝ) * Htilde_c *
        ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    have hH_decomp : H = H₀ + H_c := by
      have hsum : Htilde₀ + Htilde_c = Htilde := sub_add_cancel Htilde Htilde_c
      simp only [H₀, H_c, ← Matrix.mul_add, ← Matrix.add_mul, hsum, Htilde, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      calc H = 1 * H * 1 := by simp
        _ = ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) * H *
              ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              rw [matrix_unitary_mul_transpose U, matrix_unitary_mul_transpose V]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hH₀_rank : H₀.rank ≤ 2 * r := by
      rw [rank_unitary_mul_mul_unitary]
      let R₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i.val < r then Htilde₀ i j else 0
      let R₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i.val < r then 0 else Htilde₀ i j
      have hsplit : Htilde₀ = R₁ + R₂ := by ext i j; by_cases hi : i.val < r <;> simp [R₁, R₂, hi]
      have hS_card : (Finset.univ.filter fun i : Fin n ↦ i.val < r).card ≤ r := by
        have hsub : (Finset.univ.filter fun i : Fin n ↦ i.val < r).image Fin.val ⊆
            Finset.range r := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range r)
      have hR₁ : R₁.rank ≤ r :=
        (rank_le_card_nonzero_rows R₁ (Finset.univ.filter fun i : Fin n ↦ i.val < r)
          fun i hi j ↦ by
            have hge : ¬ i.val < r := by simpa using hi
            simp [R₁, hge]).trans hS_card
      have hR₂ : R₂.rank ≤ r :=
        (rank_le_card_nonzero_cols R₂ (Finset.univ.filter fun j : Fin n ↦ j.val < r)
          fun j hj i ↦ by
            have hgj : ¬ j.val < r := by simpa using hj
            by_cases hi : i.val < r
            · simp [R₂, hi]
            · have hir : r ≤ i.val := by omega
              have hjr : r ≤ j.val := by omega
              simp [R₂, hi, Htilde₀, Htilde_c, embedBottomRight, B, hir, hjr,
                Nat.sub_add_cancel hir, Nat.sub_add_cancel hjr]).trans hS_card
      rw [hsplit]
      exact (rank_add_le_of_matrix R₁ R₂).trans (by omega)
    -- Block-diagonal pinching: `nuclearNorm B ≤ nuclearNorm H₀ + Δ`.
    have hpinch : nuclearNorm B ≤ nuclearNorm H₀ + Δ := by
      let W : Matrix.unitaryGroup (Fin n) ℝ := liftUnitary hrn (U₂ * star V₂)
      have hW_inner : ⟪(W : Matrix (Fin n) (Fin n) ℝ), S₀ + Htilde_c⟫_ℝ =
          nuclearNorm X₀ + nuclearNorm B := by
        rw [inner_add_right]
        have h1 : ⟪(W : Matrix (Fin n) (Fin n) ℝ), S₀⟫_ℝ = nuclearNorm X₀ := by
          rw [Matrix.frobenius_real_inner_eq_sum_mul]
          have hdiag : ∑ i : Fin n, ∑ j : Fin n,
              (W : Matrix (Fin n) (Fin n) ℝ) i j * S₀ i j =
              ∑ i : Fin n, (W : Matrix (Fin n) (Fin n) ℝ) i i * singVal X₀ ⟨i.val, by omega⟩ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp only [S₀, rectDiag_apply, ↓reduceDIte]
            · intro j _ hji
              dsimp only [S₀]
              rw [rectDiag_apply_of_ne (h := fun h ↦ hji (Fin.ext h.symm)), mul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hdiag, nuclearNorm_def]
          refine Fintype.sum_equiv (finCongr (Nat.min_self n).symm) _ _ fun i ↦ ?_
          by_cases hi : i.val < r
          · simp [W, liftUnitary, hi]; rfl
          · have h0 : singVal X₀ ⟨i.val, by omega⟩ = 0 :=
              (singVal_eq_zero_iff_rank_le X₀ _).mpr (by dsimp only; omega)
            have h0' : singVal X₀ (finCongr (Nat.min_self n).symm i) = 0 := h0
            rw [h0, h0', mul_zero]
        have h2 : ⟪(W : Matrix (Fin n) (Fin n) ℝ), Htilde_c⟫_ℝ = nuclearNorm B := by
          conv_lhs =>
            rw [show Htilde_c = embedBottomRight hrn B from rfl, hB_eq,
              embedBottomRight_mul_unitary hrn U₂ V₂ D₂]
          have hW_fac : (W : Matrix (Fin n) (Fin n) ℝ) =
              (liftUnitary hrn U₂ : Matrix (Fin n) (Fin n) ℝ) *
                (1 : Matrix (Fin n) (Fin n) ℝ) *
                (liftUnitary hrn V₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [Matrix.mul_one]
            ext i j
            simp only [W, liftUnitary, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_eq_transpose_of_trivial]
            by_cases hi : i.val < r
            · by_cases hj : j.val < r
              · rw [Finset.sum_eq_single i]
                · by_cases hij : i = j <;> simp [hi, hj, hij, eq_comm]
                · intro k _ hki; simp [hi, hki.symm]
                · intro h; exact absurd (Finset.mem_univ i) h
              · simp only [hi, ↓reduceDIte]
                have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
                simp only [hij, ↓reduceIte]
                symm
                exact Finset.sum_eq_zero fun k _ ↦ by
                  by_cases hik : i = k
                  · subst hik; simp [hi, hj]
                  · simp [hik]
            · by_cases hj : j.val < r
              · simp only [hi, hj, ↓reduceDIte]
                symm
                exact Finset.sum_eq_zero fun k _ ↦ by
                  by_cases hk : k.val < r
                  · simp [hk]
                  · have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
                    simp [hjk]
              · simp only [hi, hj, ↓reduceDIte]
                symm
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun k : Fin n ↦ ¬ k.val < r)]
                have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ ¬ k.val < r),
                    (if hk : k.val < r then (0 : ℝ) else
                      (U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                        ⟨i.val - r, by omega⟩ ⟨k.val - r, by omega⟩) *
                    (if hk : k.val < r then 0 else
                      (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
                        ⟨j.val - r, by omega⟩ ⟨k.val - r, by omega⟩) = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ by
                    have hlt : k.val < r := by simpa using hk
                    simp [hlt]
                rw [h0, add_zero]
                refine Finset.sum_bij (fun k hk ↦ ⟨k.val - r, by
                    have := (Finset.mem_filter.mp hk).2; omega⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun a ha b hb h ↦ by
                    have ha' := (Finset.mem_filter.mp ha).2
                    have hb' := (Finset.mem_filter.mp hb).2
                    exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
                  (fun t _ ↦ ⟨⟨t.val + r, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                    Fin.ext (by dsimp only; omega)⟩) fun k hk ↦ by
                    have hge : ¬ k.val < r := (Finset.mem_filter.mp hk).2
                    simp [hge]
          rw [hW_fac]
          have hVt : (liftUnitary hrn V₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ =
              ((star (liftUnitary hrn V₂) : Matrix.unitaryGroup (Fin n) ℝ) :
                Matrix (Fin n) (Fin n) ℝ) := by
            symm
            exact (Unitary.coe_star (U := liftUnitary hrn V₂)).trans
              ((Matrix.star_eq_conjTranspose _).trans
                (Matrix.conjTranspose_eq_transpose_of_trivial _))
          rw [hVt, frobenius_inner_unitary_mul_mul_unitary (liftUnitary hrn U₂)
            (star (liftUnitary hrn V₂)), Matrix.frobenius_real_inner_eq_sum_mul]
          have hdiag : ∑ i : Fin n, ∑ j : Fin n,
              (1 : Matrix (Fin n) (Fin n) ℝ) i j * embedBottomRight hrn D₂ i j =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val),
                singVal B ⟨i.val - r, by omega⟩ := by
            trans ∑ i : Fin n, embedBottomRight hrn D₂ i i
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
            · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ r ≤ i.val)]
              have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ r ≤ i.val),
                  embedBottomRight hrn D₂ i i = 0 :=
                Finset.sum_eq_zero fun i hi ↦ by
                  have hlt : ¬ r ≤ i.val := (Finset.mem_filter.mp hi).2
                  simp [embedBottomRight, hlt]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hge : r ≤ i.val := (Finset.mem_filter.mp hi).2
              simp [embedBottomRight, D₂, hge, rectDiag_apply]
          rw [hdiag, nuclearNorm_def]
          refine Finset.sum_bij (fun i hi ↦ ⟨i.val - r, by
              have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ by
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            (fun t _ ↦ ⟨⟨t.val + r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp only; omega)⟩) (fun _ _ ↦ rfl)
        rw [h1, h2]
      have hdual := frobenius_inner_le_spectralOpNorm_mul_nuclearNorm
        (W : Matrix (Fin n) (Fin n) ℝ) (S₀ + Htilde_c)
      rw [hW_inner] at hdual
      have hspec1 : spectralOpNorm (W : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
        spectralOpNorm_unitary_le_one W
      have hlower : nuclearNorm X₀ + nuclearNorm B ≤ nuclearNorm (S₀ + Htilde_c) :=
        hdual.trans (by nlinarith [nuclearNorm_nonneg (S₀ + Htilde_c)])
      have htri :
          nuclearNorm (S₀ + Htilde_c) ≤ nuclearNorm (S₀ + Htilde) + nuclearNorm Htilde₀ := by
        have heq : S₀ + Htilde_c = (S₀ + Htilde) + (-Htilde₀) := by simp [Htilde₀]
        rw [heq]
        exact (nuclearNorm_add_le _ _).trans_eq (by rw [nuclearNorm_neg])
      have hX_eq : nuclearNorm (S₀ + Htilde) = nuclearNorm X := by
        have hUX : (U : Matrix (Fin n) (Fin n) ℝ) * (S₀ + Htilde) *
            ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = X := by
          have hSVD' : X₀ = (U : Matrix (Fin n) (Fin n) ℝ) * S₀ *
              ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
            rw [← hV_star]
            simpa [S₀, RCLike.ofReal_real_eq_id] using hSVD
          rw [Matrix.mul_add, Matrix.add_mul, ← hSVD']
          have hH_back : (U : Matrix (Fin n) (Fin n) ℝ) * Htilde *
              ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = H := by
            simp only [Htilde, Unitary.coe_star, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_eq_transpose_of_trivial]
            calc (U : Matrix (Fin n) (Fin n) ℝ) *
                  ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * H * (V : Matrix (Fin n) (Fin n) ℝ)) *
                  (V : Matrix (Fin n) (Fin n) ℝ)ᵀ
                = ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) * H *
                    ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
                    simp only [Matrix.mul_assoc]
              _ = H := by rw [matrix_unitary_mul_transpose U, matrix_unitary_mul_transpose V]; simp
          rw [hH_back]
          exact add_sub_cancel X₀ X
        rw [← hUX, nuclearNorm_unitary_mul_mul_unitary]
      have hH₀_eq : nuclearNorm Htilde₀ = nuclearNorm H₀ := by
        simp only [H₀, nuclearNorm_unitary_mul_mul_unitary]
      have hΔ_ge : nuclearNorm X - nuclearNorm X₀ ≤ Δ := le_max_right _ _
      linarith
    -- Split D₂ into blocks of size s = 3 * r.
    let s : ℕ := 3 * r
    have hs_pos : 0 < s := by omega
    let numBlocks : ℕ := (n - r) / s + 1
    let D_blk : Fin numBlocks → Matrix (Fin (n - r)) (Fin (n - r)) ℝ := fun b ↦
      rectDiag (n - r) (n - r) fun k ↦
        if b.val * s ≤ k.val ∧ k.val < (b.val + 1) * s then singVal B k else 0
    let H_blk : Fin numBlocks → Matrix (Fin n) (Fin n) ℝ := fun b ↦
      (U : Matrix (Fin n) (Fin n) ℝ) *
        embedBottomRight hrn ((U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) * D_blk b *
          (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)ᵀ) *
        ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    have hD_sum : ∑ b : Fin numBlocks, D_blk b = D₂ := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        have hbi : i.val / s < numBlocks := by
          have : i.val / s ≤ (n - r) / s := Nat.div_le_div_right (Nat.le_of_lt i.isLt)
          omega
        rw [Finset.sum_eq_single ⟨i.val / s, hbi⟩]
        · have hlo : i.val / s * s ≤ i.val := Nat.div_mul_le_self i.val s
          have hhi : i.val < (i.val / s + 1) * s := by
            rw [add_mul, one_mul]
            have h1 := Nat.div_add_mod i.val s
            have h2 := Nat.mod_lt i.val hs_pos
            rw [mul_comm] at h1
            omega
          simp [D_blk, D₂, rectDiag_apply, hlo, hhi]
        · intro b _ hne
          have hnot : ¬ (b.val * s ≤ i.val ∧ i.val < (b.val + 1) * s) := by
            rintro ⟨h1, h2⟩
            have hdiv : i.val / s = b.val := by
              have hdiv_add := Nat.div_add_mod i.val s
              have hmod := Nat.mod_lt i.val hs_pos
              rw [mul_comm] at hdiv_add
              by_contra hne'
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · have hstep : (i.val / s + 1) * s ≤ b.val * s := Nat.mul_le_mul_right s hlt
                rw [add_mul, one_mul] at hstep; omega
              · have hstep : (b.val + 1) * s ≤ i.val / s * s := Nat.mul_le_mul_right s hgt
                omega
            exact hne (Fin.ext hdiv.symm)
          simp [D_blk, rectDiag_apply, hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [D_blk, D₂, rectDiag_apply, hne]
    have hHc_sum : ∑ b : Fin numBlocks, H_blk b = H_c := by
      have hembed_sum : ∑ b : Fin numBlocks,
            embedBottomRight hrn ((U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) * D_blk b *
              (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)ᵀ) =
          embedBottomRight hrn ((U₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) * D₂ *
            (V₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)ᵀ) := by
        rw [← hD_sum, Matrix.mul_sum, Matrix.sum_mul]
        ext i j; rw [Matrix.sum_apply]; simp only [embedBottomRight, Matrix.of_apply]
        by_cases h : r ≤ i.val ∧ r ≤ j.val
        · simp [h, Matrix.sum_apply]
        · simp [h]
      simp only [H_blk, ← Matrix.mul_sum, ← Matrix.sum_mul, hembed_sum, ← hB_eq, H_c, Htilde_c]
    have hVt_lift : (liftUnitary hrn V₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        ((star (liftUnitary hrn V₂) : Matrix.unitaryGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) := by
      symm
      exact (Unitary.coe_star (U := liftUnitary hrn V₂)).trans
        ((Matrix.star_eq_conjTranspose _).trans
          (Matrix.conjTranspose_eq_transpose_of_trivial _))
    have hblk_rank : ∀ b : Fin numBlocks, (H_blk b).rank ≤ s := by
      intro b
      simp only [H_blk]
      rw [rank_unitary_mul_mul_unitary, embedBottomRight_mul_unitary, hVt_lift,
        rank_unitary_mul_mul_unitary]
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦
        r ≤ i.val ∧ b.val * s ≤ i.val - r ∧ i.val - r < (b.val + 1) * s
      have hcard : S.card ≤ s := by
        have hsub : S.image (fun i : Fin n ↦ i.val - r - b.val * s) ⊆ Finset.range s := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by rw [add_mul, one_mul] at h3; omega)
        have hinj : Set.InjOn (fun i : Fin n ↦ i.val - r - b.val * s) (S : Set _) := by
          intro i hi j hj heq
          dsimp only at heq
          obtain ⟨hi1, hi2, _⟩ := (Finset.mem_filter.mp hi).2
          obtain ⟨hj1, hj2, _⟩ := (Finset.mem_filter.mp hj).2
          exact Fin.ext (by omega)
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range s)
      refine (rank_le_card_nonzero_rows _ S fun i hi j ↦ ?_).trans hcard
      simp only [embedBottomRight, D_blk, Matrix.of_apply]
      split_ifs with h1
      · by_cases hij : i.val - r = j.val - r
        · have hnot : ¬ (b.val * s ≤ i.val - r ∧ i.val - r < (b.val + 1) * s) := fun h2 ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2⟩)
          rw [hij] at hnot
          simp [rectDiag_apply, hij, hnot]
        · simp [rectDiag_apply, hij]
      · rfl
    have hblk_norm : ∀ b : Fin numBlocks,
        ‖H_blk b‖ ^ 2 =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n - r) ↦
              b.val * s ≤ k.val ∧ k.val < (b.val + 1) * s), σB k ^ 2 := by
      intro b
      simp only [H_blk]
      rw [frobenius_norm_unitary_mul_mul_unitary, embedBottomRight_mul_unitary, hVt_lift,
        frobenius_norm_unitary_mul_mul_unitary, frobenius_norm_sq_eq_sum]
      trans ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val),
          (D_blk b ⟨i.val - r, by omega⟩ ⟨i.val - r, by omega⟩) ^ 2
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ r ≤ i.val)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ r ≤ i.val),
            ∑ j : Fin n, (embedBottomRight hrn (D_blk b) i j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
            have hlt : ¬ r ≤ i.val := (Finset.mem_filter.mp hi).2
            simp [embedBottomRight, hlt]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir : r ≤ i.val := (Finset.mem_filter.mp hi).2
        rw [Finset.sum_eq_single i]
        · simp [embedBottomRight, hir]
        · intro j _ hji
          by_cases hjr : r ≤ j.val
          · have hne : i.val - r ≠ j.val - r := fun h ↦ hji (Fin.ext (by omega))
            simp [embedBottomRight, hir, hjr, D_blk, rectDiag_apply, hne]
          · simp [embedBottomRight, hjr]
        · intro h; exact absurd (Finset.mem_univ i) h
      · trans ∑ k : Fin (n - r), (D_blk b k k) ^ 2
        · refine Finset.sum_bij (fun i hi ↦ ⟨i.val - r, by
              have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ by
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            (fun k _ ↦ ⟨⟨k.val + r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp only; omega)⟩) (fun _ _ ↦ rfl)
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [D_blk, rectDiag_apply, ↓reduceDIte, σB]
          split_ifs <;> simp
    let b0 : Fin numBlocks := ⟨0, Nat.succ_pos _⟩
    have htail_norm :
        ∑ b ∈ Finset.univ.erase b0, ‖H_blk b‖ ≤ (Real.sqrt s)⁻¹ * nuclearNorm B := by
      have hstep : ∀ b : Fin numBlocks, b ≠ b0 →
          ‖H_blk b‖ ≤
            (Real.sqrt s)⁻¹ *
              ∑ k ∈ Finset.univ.filter (fun k : Fin (n - r) ↦
                (b.val - 1) * s ≤ k.val ∧ k.val < b.val * s), σB k := by
        intro b hb
        have hb_pos : 1 ≤ b.val := by
          have : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
          omega
        let Sb : Finset (Fin (n - r)) := Finset.univ.filter fun k ↦
          b.val * s ≤ k.val ∧ k.val < (b.val + 1) * s
        let Sp : Finset (Fin (n - r)) := Finset.univ.filter fun k ↦
          (b.val - 1) * s ≤ k.val ∧ k.val < b.val * s
        by_cases hSb : Sb.Nonempty
        · obtain ⟨k₀, hk₀⟩ := hSb
          have hk₀_ge : b.val * s ≤ k₀.val := (Finset.mem_filter.mp hk₀).2.1
          have hbs_le : b.val * s ≤ n - r := le_trans hk₀_ge (Nat.le_of_lt k₀.isLt)
          have hSp_card : Sp.card = s := by
            have hbij : Sp.card = (Finset.range s).card := by
              refine Finset.card_bij (fun k _ ↦ k.val - (b.val - 1) * s)
                (fun k hk ↦ Finset.mem_range.mpr (by
                  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
                  have : (b.val - 1) * s + s = b.val * s := by
                    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hb_pos]
                  omega))
                (fun a ha b' hb' h ↦ by
                  have ha1 := (Finset.mem_filter.mp ha).2.1
                  have hb1 := (Finset.mem_filter.mp hb').2.1
                  exact Fin.ext (by omega))
                (fun t ht ↦ by
                  have ht' := Finset.mem_range.mp ht
                  have heq : (b.val - 1) * s + s = b.val * s := by
                    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hb_pos]
                  refine ⟨⟨(b.val - 1) * s + t, by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
                    by dsimp only; omega⟩)
            rw [hbij, Finset.card_range]
          have hSb_card : Sb.card ≤ s := by
            have hsub : Sb.image (fun k : Fin (n - r) ↦ k.val - b.val * s) ⊆ Finset.range s := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
              obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
              rw [add_mul, one_mul] at h2; exact Finset.mem_range.mpr (by omega)
            have hinj : Set.InjOn (fun k : Fin (n - r) ↦ k.val - b.val * s) (Sb : Set _) := by
              intro a ha b' hb' h
              dsimp only at h
              have ha1 := (Finset.mem_filter.mp ha).2.1
              have hb1 := (Finset.mem_filter.mp hb').2.1
              exact Fin.ext (by omega)
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range s)
          let avg : ℝ := (s : ℝ)⁻¹ * ∑ k ∈ Sp, σB k
          have hσ_le : ∀ k ∈ Sb, σB k ≤ avg := by
            intro k hk
            have hk_ge : b.val * s ≤ k.val := (Finset.mem_filter.mp hk).2.1
            have hle_all : ∀ j ∈ Sp, σB k ≤ σB j := fun j hj ↦ by
              have hj_lt : j.val < b.val * s := (Finset.mem_filter.mp hj).2.2
              exact singVal_antitone B (show (⟨j.val, _⟩ : Fin (min (n - r) (n - r))) ≤
                ⟨k.val, _⟩ from Nat.le_of_lt (lt_of_lt_of_le hj_lt hk_ge))
            have hsum_ge : (s : ℝ) * σB k ≤ ∑ j ∈ Sp, σB j := by
              calc (s : ℝ) * σB k = (Sp.card : ℝ) * σB k := by rw [hSp_card]
                _ = ∑ _j ∈ Sp, σB k := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ j ∈ Sp, σB j := Finset.sum_le_sum hle_all
            have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
            dsimp only [avg]; rw [← div_eq_inv_mul, le_div_iff₀ hs_r]; linarith
          have hsq : ‖H_blk b‖ ^ 2 ≤ ((Real.sqrt s)⁻¹ * ∑ k ∈ Sp, σB k) ^ 2 := by
            rw [hblk_norm b]
            have hsum_le : ∑ k ∈ Sb, σB k ^ 2 ≤ (Sb.card : ℝ) * avg ^ 2 := by
              calc ∑ k ∈ Sb, σB k ^ 2
                  ≤ ∑ _k ∈ Sb, avg ^ 2 := Finset.sum_le_sum fun k hk ↦
                      pow_le_pow_left₀ (singVal_nonneg B _) (hσ_le k hk) 2
                _ = (Sb.card : ℝ) * avg ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_r : (Sb.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hSb_card
            have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
            calc ∑ k ∈ Sb, σB k ^ 2
                ≤ (Sb.card : ℝ) * avg ^ 2 := hsum_le
              _ ≤ (s : ℝ) * avg ^ 2 := mul_le_mul_of_nonneg_right hcard_r (sq_nonneg _)
              _ = ((Real.sqrt s)⁻¹ * ∑ k ∈ Sp, σB k) ^ 2 := by
                  dsimp only [avg]
                  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hs_r.le]
                  field_simp [hs_r.ne']
          have hnn_rhs : 0 ≤ (Real.sqrt s)⁻¹ * ∑ k ∈ Sp, σB k :=
            mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
              (Finset.sum_nonneg fun k _ ↦ singVal_nonneg B _)
          nlinarith [norm_nonneg (H_blk b)]
        · rw [Finset.not_nonempty_iff_eq_empty] at hSb
          have h0 : ‖H_blk b‖ ^ 2 = 0 := by
            rw [hblk_norm b]; change ∑ k ∈ Sb, σB k ^ 2 = 0; rw [hSb, Finset.sum_empty]
          rw [sq_eq_zero_iff.mp h0]
          exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (Finset.sum_nonneg fun k _ ↦ singVal_nonneg B _)
      calc ∑ b ∈ Finset.univ.erase b0, ‖H_blk b‖
          ≤ ∑ b ∈ Finset.univ.erase b0,
              (Real.sqrt s)⁻¹ *
                ∑ k ∈ Finset.univ.filter (fun k : Fin (n - r) ↦
                  (b.val - 1) * s ≤ k.val ∧ k.val < b.val * s), σB k :=
            Finset.sum_le_sum fun b hb ↦ hstep b (Finset.ne_of_mem_erase hb)
        _ = (Real.sqrt s)⁻¹ *
              ∑ b ∈ Finset.univ.erase b0,
                ∑ k ∈ Finset.univ.filter (fun k : Fin (n - r) ↦
                  (b.val - 1) * s ≤ k.val ∧ k.val < b.val * s), σB k := by rw [Finset.mul_sum]
        _ ≤ (Real.sqrt s)⁻¹ * nuclearNorm B := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
            rw [← Finset.sum_biUnion]
            · have hle := Finset.sum_le_univ_sum_of_nonneg (s := (Finset.univ.erase b0).biUnion
                fun b ↦ Finset.univ.filter fun k : Fin (n - r) ↦
                  (b.val - 1) * s ≤ k.val ∧ k.val < b.val * s)
                (f := σB) (fun k ↦ singVal_nonneg B _)
              refine hle.trans_eq ?_
              rw [nuclearNorm_def]
              exact Fintype.sum_equiv (finCongr (Nat.min_self (n - r)).symm) _ _ fun _ ↦ rfl
            · intro b₁ hb₁ b₂ hb₂ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro k hk₁ hk₂
              obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hk₁).2
              obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hk₂).2
              have hb1p : 1 ≤ b₁.val := by
                have : b₁.val ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hb₁) (Fin.ext h0)
                omega
              have hb2p : 1 ≤ b₂.val := by
                have : b₂.val ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hb₂) (Fin.ext h0)
                omega
              rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
              · have hstep : b₁.val * s ≤ (b₂.val - 1) * s := Nat.mul_le_mul_right s (by omega)
                omega
              · have hstep : b₂.val * s ≤ (b₁.val - 1) * s := Nat.mul_le_mul_right s (by omega)
                omega
    have hH₀_orth : ‖H₀‖ ≤ ‖H₀ + H_blk b0‖ := by
      have hinner0 : ⟪H₀, H_blk b0⟫_ℝ = 0 := by
        simp only [H₀, H_blk]
        rw [frobenius_inner_unitary_mul_mul_unitary U (star V),
          Matrix.frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h : r ≤ i.val ∧ r ≤ j.val
        · have h0 : Htilde₀ i j = 0 := by
            simp [Htilde₀, Htilde_c, embedBottomRight, B, h.1, h.2,
              Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2]
          rw [h0, zero_mul]
        · simp [embedBottomRight, h]
      have hsq : ‖H₀ + H_blk b0‖ ^ 2 = ‖H₀‖ ^ 2 + ‖H_blk b0‖ ^ 2 := by
        rw [norm_add_sq_real, hinner0]; ring
      nlinarith [norm_nonneg H₀, norm_nonneg (H₀ + H_blk b0), sq_nonneg ‖H_blk b0‖]
    have htail_le :
        ∑ b ∈ Finset.univ.erase b0, ‖H_blk b‖ ≤
          Real.sqrt (2 / 3) * ‖H₀ + H_blk b0‖ + (Real.sqrt s)⁻¹ * Δ := by
      have hH₀_nuc : nuclearNorm H₀ ≤ Real.sqrt (2 * r) * ‖H₀‖ := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using nuclearNorm_le_sqrt_rank_mul_frobenius hH₀_rank
      have hratio : (Real.sqrt s)⁻¹ * Real.sqrt (2 * r) = Real.sqrt (2 / 3) := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hs_eq : (s : ℝ) = 3 * (r : ℝ) := by exact_mod_cast (rfl : s = 3 * r)
        rw [hs_eq, ← div_eq_inv_mul, ← Real.sqrt_div (by positivity)]
        congr 1; field_simp [hr_pos.ne']
      calc ∑ b ∈ Finset.univ.erase b0, ‖H_blk b‖
          ≤ (Real.sqrt s)⁻¹ * nuclearNorm B := htail_norm
        _ ≤ (Real.sqrt s)⁻¹ * (nuclearNorm H₀ + Δ) :=
            mul_le_mul_of_nonneg_left hpinch (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ (Real.sqrt s)⁻¹ * (Real.sqrt (2 * r) * ‖H₀‖ + Δ) := by gcongr
        _ = Real.sqrt (2 / 3) * ‖H₀‖ + (Real.sqrt s)⁻¹ * Δ := by rw [mul_add, ← mul_assoc, hratio]
        _ ≤ Real.sqrt (2 / 3) * ‖H₀ + H_blk b0‖ + (Real.sqrt s)⁻¹ * Δ := by gcongr
    have hH_split : H = (H₀ + H_blk b0) + ∑ b ∈ Finset.univ.erase b0, H_blk b := by
      rw [hH_decomp, ← hHc_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ b0), add_assoc]
    have h01_rank : (H₀ + H_blk b0).rank ≤ min (5 * r) n := by
      rw [hmin]
      exact (rank_add_le_of_matrix H₀ (H_blk b0)).trans (by have := hblk_rank b0; omega)
    have h01_low : Real.sqrt (10 / 11) * ‖H₀ + H_blk b0‖ ≤
        ‖WithLp.toLp 2 (matSensingOp A (H₀ + H_blk b0))‖ := by
      have h1 := (hRIP.2 (H₀ + H_blk b0) h01_rank).1
      have hsq : (Real.sqrt (10 / 11) * ‖H₀ + H_blk b0‖) ^ 2 ≤
          ‖WithLp.toLp 2 (matSensingOp A (H₀ + H_blk b0))‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (matSensingOp A (H₀ + H_blk b0))),
        norm_nonneg (H₀ + H_blk b0), Real.sqrt_nonneg (10 / 11 : ℝ)]
    have hblk_up : ∀ b : Fin numBlocks,
        ‖WithLp.toLp 2 (matSensingOp A (H_blk b))‖ ≤ Real.sqrt (12 / 11) * ‖H_blk b‖ := by
      intro b
      have hbr : (H_blk b).rank ≤ min (5 * r) n := by
        rw [hmin]; exact (hblk_rank b).trans (by omega)
      have h1 := (hRIP.2 (H_blk b) hbr).2
      have hsq : ‖WithLp.toLp 2 (matSensingOp A (H_blk b))‖ ^ 2 ≤
          (Real.sqrt (12 / 11) * ‖H_blk b‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
      have hrhs_nn : 0 ≤ Real.sqrt (12 / 11) * ‖H_blk b‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (WithLp.toLp 2 (matSensingOp A (H_blk b)))]
    have hlin_sum : ∀ (S : Finset (Fin numBlocks)) (f : Fin numBlocks → Matrix (Fin n) (Fin n) ℝ),
        WithLp.toLp 2 (matSensingOp A (∑ b ∈ S, f b)) =
          ∑ b ∈ S, WithLp.toLp 2 (matSensingOp A (f b)) := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => ext t; simp [matSensingOp_zero]
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, matSensingOp_add]
        ext t
        have hti := congrArg (fun v : EuclideanSpace ℝ (Fin α) ↦ v t) ih
        simpa using hti
    have htri_op :
        ‖WithLp.toLp 2 (matSensingOp A (H₀ + H_blk b0))‖ ≤
          ‖WithLp.toLp 2 (matSensingOp A H)‖ +
            ∑ b ∈ Finset.univ.erase b0, ‖WithLp.toLp 2 (matSensingOp A (H_blk b))‖ := by
      have heq : WithLp.toLp 2 (matSensingOp A (H₀ + H_blk b0)) =
          WithLp.toLp 2 (matSensingOp A H) -
            ∑ b ∈ Finset.univ.erase b0, WithLp.toLp 2 (matSensingOp A (H_blk b)) := by
        rw [← hlin_sum]
        ext t
        have hsub : H - ∑ b ∈ Finset.univ.erase b0, H_blk b = H₀ + H_blk b0 := by
          rw [hH_split]; abel
        rw [← hsub, matSensingOp_sub]; rfl
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have htail_op :
        ∑ b ∈ Finset.univ.erase b0, ‖WithLp.toLp 2 (matSensingOp A (H_blk b))‖ ≤
          Real.sqrt (12 / 11) * ∑ b ∈ Finset.univ.erase b0, ‖H_blk b‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ ↦ hblk_up b
    have hprod_sqrt : Real.sqrt (12 / 11) * Real.sqrt (2 / 3) = Real.sqrt (8 / 11) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
    have hgap : (1 / 11 : ℝ) ≤ Real.sqrt (10 / 11) - Real.sqrt (8 / 11) := by
      have h1 : Real.sqrt (10 / 11) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h2 : Real.sqrt (8 / 11) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hdiff : (Real.sqrt (10 / 11) - Real.sqrt (8 / 11)) *
          (Real.sqrt (10 / 11) + Real.sqrt (8 / 11)) = 2 / 11 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 11),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 11)]
      have hpos : 0 < Real.sqrt (10 / 11) + Real.sqrt (8 / 11) := by positivity
      nlinarith
    have hcoeff_Δ : Real.sqrt (12 / 11) * (Real.sqrt s)⁻¹ ≤ 1 := by
      have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
      have hs_pos' : (0 : ℝ) < (s : ℝ) := by linarith
      rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hs_pos')]
      exact Real.sqrt_le_sqrt (by linarith)
    have h01_bound :
        ‖H₀ + H_blk b0‖ ≤ 11 * ‖WithLp.toLp 2 (matSensingOp A H)‖ + 11 * Δ := by
      have hcomb :
          (Real.sqrt (10 / 11) - Real.sqrt (8 / 11)) * ‖H₀ + H_blk b0‖ ≤
            ‖WithLp.toLp 2 (matSensingOp A H)‖ + Δ := by
        have h1 : Real.sqrt (10 / 11) * ‖H₀ + H_blk b0‖ ≤
            ‖WithLp.toLp 2 (matSensingOp A H)‖ +
              Real.sqrt (12 / 11) * (Real.sqrt (2 / 3) * ‖H₀ + H_blk b0‖ + (Real.sqrt s)⁻¹ * Δ) :=
          h01_low.trans (htri_op.trans (add_le_add le_rfl (htail_op.trans
            (mul_le_mul_of_nonneg_left htail_le (Real.sqrt_nonneg _)))))
        rw [mul_add, ← mul_assoc, hprod_sqrt, ← mul_assoc] at h1
        have h2 : Real.sqrt (12 / 11) * (Real.sqrt s)⁻¹ * Δ ≤ 1 * Δ :=
          mul_le_mul_of_nonneg_right hcoeff_Δ hΔ_nn
        linarith
      have h3 : (1 / 11 : ℝ) * ‖H₀ + H_blk b0‖ ≤
          (Real.sqrt (10 / 11) - Real.sqrt (8 / 11)) * ‖H₀ + H_blk b0‖ :=
        mul_le_mul_of_nonneg_right hgap (norm_nonneg _)
      linarith
    have hsqrt23 : Real.sqrt (2 / 3) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hinv_s : (Real.sqrt s)⁻¹ ≤ 1 := by
      have hs1 : (1 : ℝ) ≤ Real.sqrt s := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hs_pos)
      exact inv_le_one_of_one_le₀ hs1
    calc ‖H‖
        = ‖(H₀ + H_blk b0) + ∑ b ∈ Finset.univ.erase b0, H_blk b‖ := by rw [← hH_split]
      _ ≤ ‖H₀ + H_blk b0‖ + ∑ b ∈ Finset.univ.erase b0, ‖H_blk b‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ‖H₀ + H_blk b0‖ + (Real.sqrt (2 / 3) * ‖H₀ + H_blk b0‖ + (Real.sqrt s)⁻¹ * Δ) := by gcongr
      _ ≤ 2 * ‖H₀ + H_blk b0‖ + Δ := by
          have h1 : Real.sqrt (2 / 3) * ‖H₀ + H_blk b0‖ ≤ 1 * ‖H₀ + H_blk b0‖ :=
            mul_le_mul_of_nonneg_right hsqrt23 (norm_nonneg _)
          have h2 : (Real.sqrt s)⁻¹ * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hinv_s hΔ_nn
          linarith
      _ ≤ 22 * ‖WithLp.toLp 2 (matSensingOp A H)‖ + 25 * Δ := by linarith

/-- **Theorem 4.1 (`thm:iso`, Recht–Fazel–Parrilo 2010)**:
Let `𝒜 : ℝ^{n × n} → ℝ^α` be the i.i.d. symmetric `± 1 / √α` Bernoulli sensing map with
`α ≥ 250000000 * max (min (5 * k) n * (2 * n + 1)) (log ζ⁻¹)` (`O(n k + log ζ⁻¹) ⊆ O(n k log n)`
for `ζ = n^{-c}`). Then with probability at least `1 - ζ`, simultaneously for every `r` with
`1 ≤ r ≤ min k (n / 2)` and every `X₀ : Matrix (Fin n) (Fin n) ℝ` of rank at most `r`:
1. `X₀` is the unique rank-`≤ r` solution to `𝒜(X) = 𝒜(X₀)`;
2. `X₀` is the unique minimizer of the nuclear norm `‖X‖_*` subject to `𝒜(X) = 𝒜(X₀)`. -/
theorem thm_iso {α n k : ℕ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    {ζ : ℝ} (hζ0 : 0 < ζ)
    (hα : (bernoulliRIPConst : ℝ) *
      max ((min (5 * k) n : ℝ) * (2 * n + 1)) (Real.log ζ⁻¹) ≤ (α : ℝ)) :
    1 - ζ ≤ (bernoulliMeasure α n).real
      {ω | ∀ (r : ℕ), 1 ≤ r → r ≤ min k (n / 2) →
        ∀ (X₀ : Matrix (Fin n) (Fin n) ℝ), X₀.rank ≤ r →
          (∀ X : Matrix (Fin n) (Fin n) ℝ, X.rank ≤ r →
            matSensingOp (bernoulliSensingOp α n ω) X =
              matSensingOp (bernoulliSensingOp α n ω) X₀ → X = X₀) ∧
          (∀ X : Matrix (Fin n) (Fin n) ℝ,
            matSensingOp (bernoulliSensingOp α n ω) X =
              matSensingOp (bernoulliSensingOp α n ω) X₀ →
            nuclearNorm X ≤ nuclearNorm X₀ → X = X₀)} := by
  have : IsProbabilityMeasure (bernoulliMeasure α n) :=
    isProbabilityMeasure_bernoulliMeasure α n
  have hq1 : 1 ≤ min (5 * k) n := le_min (by omega) hn1
  have hqn : min (5 * k) n ≤ n := Nat.min_le_right _ _
  have hα' : (bernoulliRIPConst : ℝ) *
      max (((min (5 * k) n : ℕ) : ℝ) * (2 * n + 1)) (Real.log ζ⁻¹) ≤ (α : ℝ) := by
    simpa [Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat] using hα
  refine (bernoulliMatrix_isMatRIP hq1 hqn hζ0 hα').trans
    (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hRIP r hr1 hrle X₀ hX₀
  have hrk : r ≤ k := le_trans hrle (Nat.min_le_left _ _)
  have h2rn : 2 * r ≤ n := by have := le_trans hrle (Nat.min_le_right _ _); omega
  constructor
  · intro X hX heq
    have hdiff_rank : (X - X₀).rank ≤ min (5 * k) n := by
      have h1 : (X - X₀).rank ≤ X.rank + X₀.rank := by
        rw [sub_eq_add_neg]
        have hneg : (-X₀).rank = X₀.rank := by
          have hr : LinearMap.range (-X₀).mulVecLin = LinearMap.range X₀.mulVecLin := by
            ext v
            simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
            exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, hx]⟩,
              fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, neg_neg, hx]⟩⟩
          rw [Matrix.rank, Matrix.rank, hr]
        exact (rank_add_le_of_matrix X (-X₀)).trans_eq (by rw [hneg])
      exact h1.trans (le_min (by omega) (by omega))
    have hlow := (hRIP.2 (X - X₀) hdiff_rank).1
    have h0 : matSensingOp (bernoulliSensingOp α n ω) (X - X₀) = 0 := by
      rw [matSensingOp_sub, heq, sub_self]
    rw [h0] at hlow
    have hnorm0 : ‖X - X₀‖ = 0 := by
      have hsq : ‖X - X₀‖ ^ 2 ≤ 0 := by
        have hzero : ‖WithLp.toLp 2 (0 : Fin α → ℝ)‖ ^ 2 = 0 := by simp
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro X heq hnuc
    have hRIP_r : IsMatRIP (bernoulliSensingOp α n ω) (min (5 * r) n) (1 / 11) :=
      hRIP.mono (min_le_min_right n (Nat.mul_le_mul_left 5 hrk)) le_rfl
    have hstab := nuclearNorm_stability_of_isMatRIP hr1 hRIP_r hX₀ (X := X)
    have h0 : matSensingOp (bernoulliSensingOp α n ω) (X - X₀) = 0 := by
      rw [matSensingOp_sub, heq, sub_self]
    have hmax0 : max (0 : ℝ) (nuclearNorm X - nuclearNorm X₀) = 0 := max_eq_left (by linarith)
    rw [h0, hmax0] at hstab
    have hzero : ‖WithLp.toLp 2 (0 : Fin α → ℝ)‖ = 0 := by simp
    rw [hzero] at hstab
    have hnorm0 : ‖X - X₀‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end DeterministicRFP

end

end Papers.arxiv_2307_03529
