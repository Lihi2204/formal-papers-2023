module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2305_09361.DiscreteLyapunovGlobal

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Residual Norm Bounds and SVD Truncation Error for Extended Global Krylov Lyapunov Equations

This module formalizes Theorem 1 (`\label{theo_tensor_ext}`, lines 820–862 repaired) and the
SVD rank-truncation error analysis for Remark `\label{keyten_facto}` / Algorithm 3
(`\label{TLETGAA}`, lines 863–891) of Hamadi, Jbilou, and Ratnani, *A model reduction method for
large-scale linear multidimensional dynamical systems* (`arXiv:2305.09361`), inside
`namespace Papers.arxiv_2305_09361`:

1. **Rank-two residual norm inequality**: `norm_sq_rankTwoResidual_le`, proved via SVD unitary
   reduction to `rankTwo_diag_norm_sq_le` so that
   `‖U₁ * Vᵀ + V * U₂ᵀ + α • (V * Vᵀ)‖² ≤ ‖U₁‖² + ‖U₂‖² + α²` whenever `‖V‖ = 1` and
   `⟨U₁, V⟩ = ⟨U₂, V⟩ = 0`.
2. **Theorem 1 repaired**:
   - General bound `extGlobalLyap_res_norm_le`:
     `‖ℛ_m‖ ≤ √(‖T_m Y E_m T_{m+1,m}ᵀ‖² + ‖T_{m+1,m} E_mᵀ Y T_mᵀ‖² +`
     `‖T_{m+1,m} E_mᵀ Y E_m T_{m+1,m}ᵀ‖²)`.
   - Symmetric bound `extGlobalLyap_res_norm_le_symm` (`Yᵀ = Y`) and spectral corollary
     `extGlobalLyap_res_norm_le_of_eig`.
3. **Algorithm 3 SVD truncation bounds & witness**:
   - General Schatten-1 tail bound `extGlobalLyap_svd_factor_norm_le` (`≤ ∑_{r ≤ j} σ_j`), sharp
     for `K₁ * K₂ > 1`.
   - Exact Frobenius isometry `extGlobalLyap_svd_factor_norm_eq_of_dim_one` when `K₁ = K₂ = 1`.
   - Concrete non-diagonal Schur-stable witness `extGlobalLyap_witness`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 5.1 (lines
820–891):
* Theorem 1: `extGlobalLyap_res_norm_le`,
  `extGlobalLyap_res_norm_le_symm`, `extGlobalLyap_res_norm_le_of_eig`.
* Remark & Algorithm 3:
  `extGlobalLyap_svd_factor_norm_le`, `extGlobalLyap_svd_factor_norm_eq_of_dim_one`,
  `extGlobalLyap_witness`.

## Formalization Notes

* Theorem 1 (line 827) prints
  `‖(Y_{2m} E_{(2m)}^m T_{m+1,m}ᵀ)ᵀ Y_{2m} E_{(2m)}^m T_{m+1,m}ᵀ‖_F²` in the second term of
  `r_m`, omitting the leading `T_{m+1,m}` and squaring `Y_{2m} E_m T_{m+1,m}ᵀ`; repaired here to
  `‖T_{m+1,m} E_mᵀ Y_{2m} E_m T_{m+1,m}ᵀ‖²`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09361

open Filter
open scoped Topology Matrix Matrix.Norms.Frobenius

/-! ### 1. Rank-Two Residual Frobenius Inequality -/

private lemma frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private lemma frobenius_norm_sq_mul_orthogonal {n k : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ * P = 1)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q * Qᵀ = 1)
    (M : Matrix (Fin n) (Fin k) ℝ) :
    ‖P * M * Q‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  have h1 : Qᵀ * (Mᵀ * (Pᵀ * (P * (M * Q)))) = Qᵀ * (Mᵀ * M) * Q := by
    simp only [← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hQ, Matrix.one_mul]

private lemma trace_transpose_mul_orthogonal {n k : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ * P = 1)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q * Qᵀ = 1)
    (U V : Matrix (Fin n) (Fin k) ℝ) :
    ((P * U * Q)ᵀ * (P * V * Q)).trace = (Uᵀ * V).trace := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have h1 : Qᵀ * (Uᵀ * (Pᵀ * (P * (V * Q)))) = Qᵀ * (Uᵀ * V) * Q := by
    simp only [← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hQ, Matrix.one_mul]

private lemma sum_fin_eq_of_nat {m : ℕ} (a : ℕ) (f : Fin m → ℝ) :
    (∑ x : Fin m, if a = x.1 then f x else 0) = if ha : a < m then f ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro x _ hx; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hx
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ x.isLt) ha

private lemma sum_fin_lt_eq_min {a p : ℕ} (hp : p ≤ a) (f : ℕ → ℝ) :
    (∑ i : Fin a, if i.1 < p then f i.1 else 0) = ∑ r : Fin p, f r.1 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.isLt hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma rankTwo_diag_norm_sq_le {n k : ℕ} (s : ℕ → ℝ)
    (U₁ U₂ : Matrix (Fin n) (Fin k) ℝ) (α : ℝ)
    (hD_norm : ‖Matrix.of (fun (j : Fin n) (i : Fin k) ↦ if (j : ℕ) = i then s i else 0)‖ ^ 2 = 1)
    (hU₁ : (U₁ᵀ * Matrix.of (fun (j : Fin n) (i : Fin k) ↦
      if (j : ℕ) = i then s i else 0)).trace = 0)
    (hU₂ : (U₂ᵀ * Matrix.of (fun (j : Fin n) (i : Fin k) ↦
      if (j : ℕ) = i then s i else 0)).trace = 0) :
    let D : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun j i ↦ if (j : ℕ) = i then s i else 0
    ‖U₁ * Dᵀ + D * U₂ᵀ + α • (D * Dᵀ)‖ ^ 2 ≤ ‖U₁‖ ^ 2 + ‖U₂‖ ^ 2 + α ^ 2 := by
  intro D
  have hD_apply : ∀ a b, D a b = if (a : ℕ) = b then s b else 0 := fun _ _ ↦ rfl
  let R' := U₁ * Dᵀ + D * U₂ᵀ + α • (D * Dᵀ)
  let p := min n k
  let s' : ℕ → ℝ := fun r ↦ if r < k then s r else 0
  let u1 : ℕ → ℕ → ℝ := fun i j ↦
    if hi : i < n then if hj : j < k then U₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  let u2 : ℕ → ℕ → ℝ := fun i j ↦
    if hi : i < n then if hj : j < k then U₂ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hs_sum : ∑ r : Fin p, s' r.1 ^ 2 = 1 := by
    have hDn : (∑ j : Fin n, ∑ i : Fin k, D j i ^ 2) = 1 := by
      simpa [D, frobenius_norm_sq_eq_sum_sq] using hD_norm
    rw [← hDn]
    have hrow : ∀ j : Fin n, (∑ i : Fin k, D j i ^ 2) = if j.1 < p then s' j.1 ^ 2 else 0 := by
      intro j
      have heq : (∑ i : Fin k, D j i ^ 2) = ∑ i : Fin k, if j.1 = i.1 then s i.1 ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hD_apply]; by_cases h : (j : ℕ) = i.1 <;> simp [h]
      rw [heq, sum_fin_eq_of_nat]
      by_cases hj : j.1 < p
      · simp [hj, lt_of_lt_of_le hj (min_le_right _ _), s']
      · simp [hj, show ¬ j.1 < k from fun hjk ↦ hj (lt_min j.isLt hjk)]
    simp_rw [hrow]; exact (sum_fin_lt_eq_min (min_le_left _ _) (fun r ↦ s' r ^ 2)).symm
  have htr_sum : ∀ (M : Matrix (Fin n) (Fin k) ℝ)
      (u : ℕ → ℕ → ℝ) (hu : ∀ (i : Fin n) (j : Fin k), u i.1 j.1 = M i j),
      (Mᵀ * D).trace = ∑ r : Fin p, u r.1 r.1 * s' r.1 := by
    intro M u hu
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hcol : ∀ i : Fin k, (∑ j : Fin n, M j i * D j i) =
        if i.1 < p then u i.1 i.1 * s' i.1 else 0 := by
      intro i
      have heq : (∑ j : Fin n, M j i * D j i) =
          ∑ j : Fin n, if i.1 = j.1 then M j i * s i.1 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hD_apply]; by_cases h : (j : ℕ) = i.1
          · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'),
              ite_eq_left_iff.mpr (fun h' ↦ absurd h.symm h')]
          · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
              ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm h), mul_zero]
      rw [heq, sum_fin_eq_of_nat]
      by_cases hi : i.1 < p
      · have hin : i.1 < n := lt_of_lt_of_le hi (min_le_left _ _)
        simp [hi, hin, ← hu ⟨i.1, hin⟩ i, s', i.isLt]
      · simp [hi, show ¬ i.1 < n from fun hin ↦ hi (lt_min hin i.isLt)]
    simp_rw [hcol]; exact sum_fin_lt_eq_min (min_le_right _ _) (fun r ↦ u r r * s' r)
  have htr1_sum : ∑ r : Fin p, u1 r.1 r.1 * s' r.1 = 0 := by
    rw [← htr_sum U₁ u1 (fun i j ↦ by simp [u1, i.isLt, j.isLt])]; exact hU₁
  have htr2_sum : ∑ r : Fin p, u2 r.1 r.1 * s' r.1 = 0 := by
    rw [← htr_sum U₂ u2 (fun i j ↦ by simp [u2, i.isLt, j.isLt])]; exact hU₂
  have hR_entry : ∀ i j : Fin n, R' i j =
      u1 i.1 j.1 * s' j.1 + s' i.1 * u2 j.1 i.1 + (if i = j then α * s' i.1 ^ 2 else 0) := by
    intro i j
    simp only [R', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    have h1 : (∑ x : Fin k, U₁ i x * D j x) = u1 i.1 j.1 * s' j.1 := by
      have heq : (∑ x : Fin k, U₁ i x * D j x) =
          ∑ x : Fin k, if j.1 = x.1 then U₁ i x * s x.1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [hD_apply]; by_cases h : (j : ℕ) = x.1 <;> simp [h]
      rw [heq, sum_fin_eq_of_nat]; by_cases hj : j.1 < k <;> simp [u1, s', i.isLt, hj]
    have h2 : (∑ x : Fin k, D i x * U₂ j x) = s' i.1 * u2 j.1 i.1 := by
      have heq : (∑ x : Fin k, D i x * U₂ j x) =
          ∑ x : Fin k, if i.1 = x.1 then s x.1 * U₂ j x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [hD_apply]; by_cases h : (i : ℕ) = x.1 <;> simp [h]
      rw [heq, sum_fin_eq_of_nat]; by_cases hi : i.1 < k <;> simp [u2, s', j.isLt, hi]
    have h3 : α * (∑ x : Fin k, D i x * D j x) = if i = j then α * s' i.1 ^ 2 else 0 := by
      by_cases hij : i = j
      · subst hij
        have heq : (∑ x : Fin k, D i x * D i x) =
            ∑ x : Fin k, if i.1 = x.1 then s x.1 ^ 2 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [hD_apply]; by_cases h : (i : ℕ) = x.1 <;> simp [h, sq]
        simp only [↓reduceIte, heq, sum_fin_eq_of_nat]
        by_cases hi : i.1 < k <;> simp [s', hi]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        have hs0 : (∑ x : Fin k, D i x * D j x) = 0 := Finset.sum_eq_zero fun x _ ↦ by
          rw [hD_apply, hD_apply]; by_cases hix : (i : ℕ) = x.1
          · simp [show (j : ℕ) ≠ x.1 from fun h ↦ hij (Fin.ext (hix.trans h.symm))]
          · simp [hix]
        rw [hs0, mul_zero]
    rw [h1, h2, h3]
  have hs_pair_le : ∀ i j : Fin n, i ≠ j → s' i.1 ^ 2 + s' j.1 ^ 2 ≤ 1 := by
    intro i j hij
    by_cases hi : i.1 < p <;> by_cases hj : j.1 < p
    · have hne : (⟨i.1, hi⟩ : Fin p) ≠ ⟨j.1, hj⟩ := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
      simpa [hs_sum] using Finset.add_le_sum (fun r _ ↦ sq_nonneg (s' r.1))
        (Finset.mem_univ (⟨i.1, hi⟩ : Fin p)) (Finset.mem_univ (⟨j.1, hj⟩ : Fin p)) hne
    · have hsi : s' i.1 ^ 2 ≤ 1 := by
        simpa [hs_sum] using Finset.single_le_sum (fun r _ ↦ sq_nonneg (s' r.1))
          (Finset.mem_univ (⟨i.1, hi⟩ : Fin p))
      rw [show s' j.1 = 0 from ite_eq_right_iff.mpr fun h ↦ absurd (lt_min j.isLt h) hj]
      simpa using hsi
    · have hsj : s' j.1 ^ 2 ≤ 1 := by
        simpa [hs_sum] using Finset.single_le_sum (fun r _ ↦ sq_nonneg (s' r.1))
          (Finset.mem_univ (⟨j.1, hj⟩ : Fin p))
      rw [show s' i.1 = 0 from ite_eq_right_iff.mpr fun h ↦ absurd (lt_min i.isLt h) hi]
      simpa using hsj
    · simp [s', show ¬ i.1 < k from fun hik ↦ hi (lt_min i.isLt hik),
        show ¬ j.1 < k from fun hjk ↦ hj (lt_min j.isLt hjk)]
  have hoff : ∀ i j : Fin n, i ≠ j → R' i j ^ 2 ≤ u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2 := by
    intro i j hij
    rw [hR_entry i j, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), add_zero]
    have hsp := hs_pair_le i j hij
    nlinarith [sq_nonneg (u1 i.1 j.1 * s' i.1 - u2 j.1 i.1 * s' j.1),
      sq_nonneg (u1 i.1 j.1), sq_nonneg (u2 j.1 i.1)]
  let vv : ℕ → ℝ := fun r ↦ (u1 r r + u2 r r) / 2
  have hv_orth : ∑ r : Fin p, vv r.1 * s' r.1 = 0 := by
    have hsplit : (∑ r : Fin p, vv r.1 * s' r.1) =
        (1 / 2 : ℝ) * (∑ r : Fin p, u1 r.1 r.1 * s' r.1) +
        (1 / 2 : ℝ) * (∑ r : Fin p, u2 r.1 r.1 * s' r.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [vv]; ring
    rw [hsplit, htr1_sum, htr2_sum]; ring
  have hdiag : (∑ i : Fin n, R' i i ^ 2) ≤
      (∑ r : Fin p, (u1 r.1 r.1 ^ 2 + u2 r.1 r.1 ^ 2)) + α ^ 2 := by
    let W : Fin p → Fin p → ℝ := fun a b ↦ vv a.1 * s' b.1 + s' a.1 * vv b.1 + α * (s' a.1 * s' b.1)
    have hdiag_eq : (∑ i : Fin n, R' i i ^ 2) = ∑ r : Fin p, W r r ^ 2 := by
      have hi_term : ∀ i : Fin n, R' i i ^ 2 = if i.1 < p then
          (vv i.1 * s' i.1 + s' i.1 * vv i.1 + α * (s' i.1 * s' i.1)) ^ 2 else 0 := by
        intro i; rw [hR_entry i i]; simp only [↓reduceIte]
        by_cases hi : i.1 < p
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; dsimp only [vv]; congr 1; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
          simp [s', show ¬ i.1 < k from fun hik ↦ hi (lt_min i.isLt hik)]
      simp_rw [hi_term]
      exact sum_fin_lt_eq_min (min_le_left _ _)
        (fun r ↦ (vv r * s' r + s' r * vv r + α * (s' r * s' r)) ^ 2)
    have hdiag_le_mat : (∑ r : Fin p, W r r ^ 2) ≤ ∑ a : Fin p, ∑ b : Fin p, W a b ^ 2 :=
      Finset.sum_le_sum fun a _ ↦
        Finset.single_le_sum (fun b _ ↦ sq_nonneg (W a b)) (Finset.mem_univ a)
    have hmat_sum : (∑ a : Fin p, ∑ b : Fin p, W a b ^ 2) =
        2 * (∑ r : Fin p, vv r.1 ^ 2) + α ^ 2 := by
      have hexp : ∀ a b : Fin p, W a b ^ 2 =
          vv a.1 ^ 2 * s' b.1 ^ 2 + s' a.1 ^ 2 * vv b.1 ^ 2 + α ^ 2 * (s' a.1 ^ 2 * s' b.1 ^ 2) +
          2 * (vv a.1 * s' a.1) * (vv b.1 * s' b.1) +
          2 * α * (vv a.1 * s' a.1) * s' b.1 ^ 2 +
          2 * α * s' a.1 ^ 2 * (vv b.1 * s' b.1) := fun a b ↦ by dsimp only [W]; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [show (∑ a : Fin p, ∑ b : Fin p, vv a.1 ^ 2 * s' b.1 ^ 2) = ∑ r : Fin p, vv r.1 ^ 2 by
          simp_rw [← Finset.mul_sum, hs_sum, mul_one],
        show (∑ a : Fin p, ∑ b : Fin p, s' a.1 ^ 2 * vv b.1 ^ 2) = ∑ r : Fin p, vv r.1 ^ 2 by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hs_sum, one_mul],
        show (∑ a : Fin p, ∑ b : Fin p, α ^ 2 * (s' a.1 ^ 2 * s' b.1 ^ 2)) = α ^ 2 by
          simp_rw [← mul_assoc, ← Finset.mul_sum, hs_sum, mul_one]
          rw [← Finset.mul_sum, hs_sum, mul_one],
        show (∑ a : Fin p, ∑ b : Fin p, 2 * (vv a.1 * s' a.1) * (vv b.1 * s' b.1)) = 0 by
          simp_rw [← Finset.mul_sum, hv_orth, mul_zero, Finset.sum_const_zero],
        show (∑ a : Fin p, ∑ b : Fin p, 2 * α * (vv a.1 * s' a.1) * s' b.1 ^ 2) = 0 by
          simp_rw [← Finset.mul_sum, hs_sum, mul_one, ← Finset.mul_sum, hv_orth, mul_zero],
        show (∑ a : Fin p, ∑ b : Fin p, 2 * α * s' a.1 ^ 2 * (vv b.1 * s' b.1)) = 0 by
          simp_rw [← Finset.mul_sum, hv_orth, mul_zero, Finset.sum_const_zero]]
      ring
    have hquad_v : 2 * (∑ r : Fin p, vv r.1 ^ 2) ≤
        ∑ r : Fin p, (u1 r.1 r.1 ^ 2 + u2 r.1 r.1 ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦ by
        dsimp only [vv]; nlinarith [sq_nonneg (u1 r.1 r.1 - u2 r.1 r.1)]
    linarith [hdiag_eq, hdiag_le_mat, hmat_sum, hquad_v]
  have hoff_sum : (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else R' i j ^ 2) ≤
      (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      by_cases hij : i = j <;> simp [hij, hoff i j]
  have hdiag_in_U :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2) else 0) =
      ∑ r : Fin p, (u1 r.1 r.1 ^ 2 + u2 r.1 r.1 ^ 2) := by
    have hi_sum : ∀ i : Fin n,
        (∑ j : Fin n, if i = j then (u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2) else 0) =
        if i.1 < p then (u1 i.1 i.1 ^ 2 + u2 i.1 i.1 ^ 2) else 0 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte]
      by_cases hi : i.1 < p
      · simp [hi, u1, u2, lt_of_lt_of_le hi (min_le_right _ _)]
      · simp [hi, u1, u2, show ¬ i.1 < k from fun h ↦ hi (lt_min i.isLt h)]
    simp_rw [hi_sum]; exact sum_fin_lt_eq_min (min_le_left _ _) (fun r ↦ u1 r r ^ 2 + u2 r r ^ 2)
  have hU_sum_le : ∀ (M : Matrix (Fin n) (Fin k) ℝ)
      (u : ℕ → ℕ → ℝ) (hu : ∀ i j, u i j = if hi : i < n then if hj : j < k then
        M ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0),
      (∑ i : Fin n, ∑ j : Fin n, u i.1 j.1 ^ 2) ≤ ‖M‖ ^ 2 := by
    intro M u hu; rw [frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (∑ j : Fin n, u i.1 j.1 ^ 2) =
        ∑ b : Fin k, if b.1 < n then M i b ^ 2 else 0 := by
      have hl : (∑ j : Fin n, u i.1 j.1 ^ 2) = ∑ j : Fin n, if j.1 < k then
          u i.1 j.1 ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 < k <;> simp [hj, hu, i.isLt]
      rw [hl, ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
        (fun j hj ↦ by simp [hu, i.isLt, (Finset.mem_filter.mp hj).2])
    rw [h1]; exact Finset.sum_le_sum fun b _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have htotal_U : (∑ i : Fin n, ∑ j : Fin n, (u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2)) ≤
      ‖U₁‖ ^ 2 + ‖U₂‖ ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    refine add_le_add (hU_sum_le U₁ u1 (fun _ _ ↦ rfl)) ?_
    rw [Finset.sum_comm]; exact hU_sum_le U₂ u2 (fun _ _ ↦ rfl)
  have hsplit_sum : ∀ f : Fin n → Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, f i j) =
        (∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0) +
          ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else f i j := by
    intro f
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  have hsplit_R : ‖R'‖ ^ 2 = (∑ i : Fin n, R' i i ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else R' i j ^ 2) := by
    rw [frobenius_norm_sq_eq_sum_sq, hsplit_sum (fun i j ↦ R' i j ^ 2)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hsplit_U : (∑ r : Fin p, (u1 r.1 r.1 ^ 2 + u2 r.1 r.1 ^ 2)) +
      (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2)) =
      ∑ i : Fin n, ∑ j : Fin n, (u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2) := by
    rw [← hdiag_in_U]
    exact (hsplit_sum (fun i j ↦ u1 i.1 j.1 ^ 2 + u2 j.1 i.1 ^ 2)).symm
  linarith [hsplit_R, hdiag, hoff_sum, hsplit_U, htotal_U]

private lemma norm_sq_rankTwoResidual_le {n k : ℕ}
    (V U₁ U₂ : Matrix (Fin n) (Fin k) ℝ) (α : ℝ)
    (hV : ‖V‖ = 1) (hU₁ : (U₁ᵀ * V).trace = 0) (hU₂ : (U₂ᵀ * V).trace = 0) :
    ‖U₁ * Vᵀ + V * U₂ᵀ + α • (V * Vᵀ)‖ ^ 2 ≤ ‖U₁‖ ^ 2 + ‖U₂‖ ^ 2 + α ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let f := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨U_iso, V_iso, hL⟩ :=
    (Matrix.toEuclideanLin V).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let s : ℕ → ℝ := (Matrix.toEuclideanLin V).singularValues
  let D : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun j i ↦ if (j : ℕ) = i then s i else 0
  let P : Matrix (Fin n) (Fin n) ℝ := U_iso.toMatrix f.toBasis f.toBasis
  let Q : Matrix (Fin k) (Fin k) ℝ := V_iso.toMatrix e.toBasis e.toBasis
  have hcU : (U_iso : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      U_iso.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V_iso : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
      V_iso.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hL
  have hV_mat : LinearMap.toMatrix e.toBasis f.toBasis (Matrix.toEuclideanLin V) = V := by
    ext j i; simp [LinearMap.toMatrix_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, e, f]
  have hSVD : V = P * D * Q := by
    have hm := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hL
    rw [hV_mat, LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis, LinearMap.toMatrix_toLin] at hm
    simpa [P, Q, D, s, Matrix.mul_assoc] using hm
  have hP_mem : P ∈ Matrix.unitaryGroup (Fin n) ℝ := U_iso.toMatrix_mem_unitaryGroup f f
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin k) ℝ := V_iso.toMatrix_mem_unitaryGroup e e
  have hPPt : P * Pᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hP_mem
  have hPtP : Pᵀ * P = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hP_mem
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ_mem
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ_mem
  let U₁' : Matrix (Fin n) (Fin k) ℝ := Pᵀ * U₁ * Qᵀ
  let U₂' : Matrix (Fin n) (Fin k) ℝ := Pᵀ * U₂ * Qᵀ
  have hD_eq : Pᵀ * V * Qᵀ = D := by
    rw [hSVD]
    calc Pᵀ * (P * D * Q) * Qᵀ = (Pᵀ * P) * D * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hPtP, hQQt, Matrix.one_mul, Matrix.mul_one]
  have hR_conj :
      Pᵀ * (U₁ * Vᵀ + V * U₂ᵀ + α • (V * Vᵀ)) * P = U₁' * Dᵀ + D * U₂'ᵀ + α • (D * Dᵀ) := by
    have hVt : Vᵀ = Qᵀ * Dᵀ * Pᵀ := by
      rw [hSVD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    have hU₂t : U₂'ᵀ = Q * U₂ᵀ * P := by simp [U₂', Matrix.transpose_mul, Matrix.mul_assoc]
    have ht1 : Pᵀ * (U₁ * Vᵀ) * P = U₁' * Dᵀ := by
      rw [hVt]
      calc Pᵀ * (U₁ * (Qᵀ * Dᵀ * Pᵀ)) * P = (Pᵀ * U₁ * Qᵀ) * Dᵀ * (Pᵀ * P) := by
            simp only [Matrix.mul_assoc]
        _ = U₁' * Dᵀ := by rw [hPtP, Matrix.mul_one]
    have ht2 : Pᵀ * (V * U₂ᵀ) * P = D * U₂'ᵀ := by
      rw [hSVD, hU₂t]
      calc Pᵀ * (P * D * Q * U₂ᵀ) * P = (Pᵀ * P) * D * (Q * U₂ᵀ * P) := by
            simp only [Matrix.mul_assoc]
        _ = D * (Q * U₂ᵀ * P) := by rw [hPtP, Matrix.one_mul]
    have ht3 : Pᵀ * (V * Vᵀ) * P = D * Dᵀ := by
      rw [hVt]; conv_lhs => lhs; rhs; lhs; rw [hSVD]
      calc Pᵀ * (P * D * Q * (Qᵀ * Dᵀ * Pᵀ)) * P =
            (Pᵀ * P) * D * (Q * Qᵀ) * Dᵀ * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
        _ = D * Dᵀ := by simp only [hPtP, hQQt, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, ht1, ht2, ht3]
  have hPtPt : (Pᵀ)ᵀ * Pᵀ = 1 := by simpa using hPPt
  have hnorm_R : ‖U₁ * Vᵀ + V * U₂ᵀ + α • (V * Vᵀ)‖ ^ 2 =
      ‖U₁' * Dᵀ + D * U₂'ᵀ + α • (D * Dᵀ)‖ ^ 2 := by
    have h := (frobenius_norm_sq_mul_orthogonal hPtPt hPPt
      (U₁ * Vᵀ + V * U₂ᵀ + α • (V * Vᵀ))).symm
    rwa [hR_conj] at h
  have hnorm_U₁ : ‖U₁'‖ ^ 2 = ‖U₁‖ ^ 2 :=
    frobenius_norm_sq_mul_orthogonal hPtPt hQtQ U₁
  have hnorm_U₂ : ‖U₂'‖ ^ 2 = ‖U₂‖ ^ 2 :=
    frobenius_norm_sq_mul_orthogonal hPtPt hQtQ U₂
  have hnorm_D : ‖D‖ ^ 2 = 1 := by
    rw [← hD_eq, frobenius_norm_sq_mul_orthogonal hPtPt hQtQ V, hV, one_pow]
  have htr₁ : (U₁'ᵀ * D).trace = 0 := by
    rw [← hD_eq]; exact (trace_transpose_mul_orthogonal hPtPt hQtQ U₁ V).trans hU₁
  have htr₂ : (U₂'ᵀ * D).trace = 0 := by
    rw [← hD_eq]; exact (trace_transpose_mul_orthogonal hPtPt hQtQ U₂ V).trans hU₂
  rw [hnorm_R, ← hnorm_U₁, ← hnorm_U₂]
  exact rankTwo_diag_norm_sq_le s U₁' U₂' α hnorm_D htr₁ htr₂

/-! ### 2. Theorem 1 Repaired Residual Bounds -/

private lemma tensor4Inner_add_left {J₁ J₂ K₁ K₂ : ℕ}
    (X Y Z : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner (X + Y) Z = tensor4Inner X Z + tensor4Inner Y Z := by
  simp only [tensor4Inner_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

private lemma tensor4Inner_smul_left {J₁ J₂ K₁ K₂ : ℕ}
    (c : ℝ) (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner (c • X) Y = c * tensor4Inner X Y := by
  simp only [tensor4Inner_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

private lemma tensor4Inner_smul_right {J₁ J₂ K₁ K₂ : ℕ}
    (c : ℝ) (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X (c • Y) = c * tensor4Inner X Y := by
  simp only [tensor4Inner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma tensor4Inner_sum_left {ι : Type*} (s : Finset ι) {J₁ J₂ K₁ K₂ : ℕ}
    (f : ι → Tensor4 J₁ J₂ K₁ K₂ ℝ) (Z : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner (∑ i ∈ s, f i) Z = ∑ i ∈ s, tensor4Inner (f i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor4Inner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensor4Inner_add_left, ih]

private lemma norm_sq_sum_orthonormal_slices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J₁ J₂ K₁ K₂ : ℕ} (c : ι → ℝ) (v : ι → Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (hv : ∀ i j : ι, tensor4Inner (v i) (v j) = if i = j then 1 else 0) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, c i ^ 2 := by
  rw [← tensor4Inner_self_eq_norm_sq, tensor4Inner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensor4Inner_smul_left, tensor4Inner_symm, tensor4Inner_sum_left]
  have hsum : (∑ j : ι, tensor4Inner (c j • v j) (v i)) = c i := by
    have heach : ∀ j : ι, tensor4Inner (c j • v j) (v i) = if j = i then c i else 0 := by
      intro j
      rw [tensor4Inner_smul_left, hv j i]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp [heach]
  rw [hsum, sq]

/-- **Theorem 1 (`\label{theo_tensor_ext}`, general asymmetric form)**: when `Y` solves
`Y - T_m Y T_mᵀ = B_m B_mᵀ` after `m > 0` non-degenerate steps of TEGA with invertible `A`,
`‖ℛ_m‖ ≤ √(‖T_m Y E_m T_{m+1,m}ᵀ‖² + ‖T_{m+1,m} E_mᵀ Y T_mᵀ‖² +`
`‖T_{m+1,m} E_mᵀ Y E_m T_{m+1,m}ᵀ‖²)`.
-/
theorem extGlobalLyap_res_norm_le {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    {Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hY : Y - tegaT A B m * Y * (tegaT A B m)ᵀ =
      extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) :
    let M₀₁ := tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
    let M₁₀ := tegaTSubBlock A B m * (tegaE m)ᵀ * Y * (tegaT A B m)ᵀ
    let M₁₁ := tegaTSubBlock A B m * (tegaE m)ᵀ * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
    ‖extGlobalLyapRes A B m Y‖ ≤
      Real.sqrt (‖M₀₁‖ ^ 2 + ‖M₁₀‖ ^ 2 + ‖M₁₁‖ ^ 2) := by
  dsimp only
  let M₀₁ := tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
  let M₁₀ := tegaTSubBlock A B m * (tegaE m)ᵀ * Y * (tegaT A B m)ᵀ
  let M₁₁ := tegaTSubBlock A B m * (tegaE m)ᵀ * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
  let M := extBlockMatrix 0 (-M₀₁) (-M₁₀) (-M₁₁)
  have hres_eq := extGlobalLyap_res_eq hA B hm hω hh hY
  have hbot := tegaTSubBlock_one_row_eq_zero hA B hm hω hh
  have hM₀₁_col1 : ∀ r : Fin (2 * m), M₀₁ r 1 = 0 := fun r ↦ by
    simp only [M₀₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hbot.1, hbot.2,
      mul_zero, add_zero]
  have hM₁₀_row1 : ∀ s : Fin (2 * m), M₁₀ 1 s = 0 := fun s ↦ by
    simp only [M₁₀, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hbot.1, hbot.2, zero_mul,
      add_zero]
  have hM₁₁_01 : M₁₁ 0 1 = 0 := by
    simp only [M₁₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hbot.1, hbot.2,
      mul_zero, add_zero]
  have hM₁₁_10 : M₁₁ 1 0 = 0 := by
    simp only [M₁₁, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hbot.1, hbot.2, zero_mul,
      add_zero]
  have hM₁₁_11 : M₁₁ 1 1 = 0 := by
    simp only [M₁₁, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hbot.1, hbot.2, zero_mul,
      add_zero]
  let V : Fin (2 * (m + 1)) → Tensor4 J₁ J₂ K₁ K₂ ℝ :=
    fun r ↦ rowBlockSlice (tegaBasis A B (m + 1)) r
  have hbasis_orth : diamondProd (tegaBasis A B (m + 1)) (tegaBasis A B (m + 1)) = 1 :=
    tegaBasis_diamond_self A B hω hh
  have hV_inner : ∀ i j : Fin (2 * (m + 1)), tensor4Inner (V i) (V j) = if i = j then 1 else 0 := by
    intro i j
    have hij := congr_fun (congr_fun hbasis_orth i) j
    rw [diamondProd_apply] at hij
    simpa [V, Matrix.one_apply] using hij
  let W : Tensor4 J₁ J₂ K₁ K₂ ℝ := V ⟨2 * m, by omega⟩
  let U₁ : Tensor4 J₁ J₂ K₁ K₂ ℝ := ∑ r : Fin (2 * m), (-M₀₁ r 0) • V ⟨r.1, by omega⟩
  let U₂ : Tensor4 J₁ J₂ K₁ K₂ ℝ := ∑ s : Fin (2 * m), (-M₁₀ 0 s) • V ⟨s.1, by omega⟩
  let α : ℝ := -M₁₁ 0 0
  have hres_decomp : extGlobalLyapRes A B m Y = U₁ * Wᵀ + W * U₂ᵀ + α • (W * Wᵀ) := by
    rw [hres_eq, rowBlockSeq_mul_circledast_mul_transpose]
    change ∑ r : Fin (2 * (m + 1)), ∑ s : Fin (2 * (m + 1)), M r s • (V r * (V s)ᵀ) = _
    have hsplit_idx : ∀ g : Fin (2 * (m + 1)) → Tensor4 J₁ J₂ J₁ J₂ ℝ,
        (∑ i : Fin (2 * (m + 1)), g i) =
          (∑ i : Fin (2 * m), g ⟨i.1, by omega⟩) +
            g ⟨2 * m, by omega⟩ + g ⟨2 * m + 1, by omega⟩ := by
      intro g
      have h1 : (∑ i : Fin (2 * (m + 1)), g i) =
          ∑ i : Fin (2 * m + 2), g ⟨i.1, by omega⟩ := by
        rw [← Equiv.sum_comp (finCongr (show 2 * (m + 1) = 2 * m + 2 by omega))]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit_idx]
    simp_rw [hsplit_idx]
    have h00 : (∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
        M ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ • (V ⟨r.1, by omega⟩ * (V ⟨s.1, by omega⟩)ᵀ)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      simp [M, r.isLt, s.isLt]
    have h02 : (∑ r : Fin (2 * m),
        M ⟨r.1, by omega⟩ ⟨2 * m + 1, by omega⟩ •
          (V ⟨r.1, by omega⟩ * (V ⟨2 * m + 1, by omega⟩)ᵀ)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hM : M ⟨r.1, by omega⟩ ⟨2 * m + 1, by omega⟩ = 0 := by
        simp [M, r.isLt, show ¬ (2 * m + 1 < 2 * m) by omega, hM₀₁_col1 r]
      rw [hM, zero_smul]
    have h12 : M ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩ •
        (W * (V ⟨2 * m + 1, by omega⟩)ᵀ) = 0 := by
      have hM : M ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩ = 0 := by
        simp [M, show ¬ (2 * m + 1 < 2 * m) by omega, hM₁₁_01]
      rw [hM, zero_smul]
    have h20 : (∑ s : Fin (2 * m),
        M ⟨2 * m + 1, by omega⟩ ⟨s.1, by omega⟩ •
          (V ⟨2 * m + 1, by omega⟩ * (V ⟨s.1, by omega⟩)ᵀ)) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hM : M ⟨2 * m + 1, by omega⟩ ⟨s.1, by omega⟩ = 0 := by
        simp [M, s.isLt, show ¬ (2 * m + 1 < 2 * m) by omega, hM₁₀_row1 s]
      rw [hM, zero_smul]
    have h21 : M ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩ • (V ⟨2 * m + 1, by omega⟩ * Wᵀ) = 0 := by
      have hM : M ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩ = 0 := by
        simp [M, show ¬ (2 * m + 1 < 2 * m) by omega, hM₁₁_10]
      rw [hM, zero_smul]
    have h22 : M ⟨2 * m + 1, by omega⟩ ⟨2 * m + 1, by omega⟩ •
        (V ⟨2 * m + 1, by omega⟩ * (V ⟨2 * m + 1, by omega⟩)ᵀ) = 0 := by
      have hM : M ⟨2 * m + 1, by omega⟩ ⟨2 * m + 1, by omega⟩ = 0 := by
        simp [M, show ¬ (2 * m + 1 < 2 * m) by omega, hM₁₁_11]
      rw [hM, zero_smul]
    have h01 : (∑ r : Fin (2 * m), M ⟨r.1, by omega⟩ ⟨2 * m, by omega⟩ •
        (V ⟨r.1, by omega⟩ * Wᵀ)) = U₁ * Wᵀ := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hM : M ⟨r.1, by omega⟩ ⟨2 * m, by omega⟩ = -M₀₁ r 0 := by
        simp [M, r.isLt]
      rw [hM, Matrix.smul_mul]
    have h10 : (∑ s : Fin (2 * m), M ⟨2 * m, by omega⟩ ⟨s.1, by omega⟩ •
        (W * (V ⟨s.1, by omega⟩)ᵀ)) = W * U₂ᵀ := by
      rw [Matrix.transpose_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hM : M ⟨2 * m, by omega⟩ ⟨s.1, by omega⟩ = -M₁₀ 0 s := by
        simp [M, s.isLt]
      rw [hM, Matrix.transpose_smul, Matrix.mul_smul]
    have h11 : M ⟨2 * m, by omega⟩ ⟨2 * m, by omega⟩ • (W * Wᵀ) = α • (W * Wᵀ) := by
      have hM : M ⟨2 * m, by omega⟩ ⟨2 * m, by omega⟩ = α := by
        simp [M, α]
      rw [hM]
    simp only [Finset.sum_add_distrib]
    rw [h00, h02, h01, h10, h11, h12, h20, h21, h22]
    simp only [add_zero, zero_add]
    change U₁ * Wᵀ + (W * U₂ᵀ + α • (W * Wᵀ)) = U₁ * Wᵀ + W * U₂ᵀ + α • (W * Wᵀ)
    abel
  have hW_norm : ‖W‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← tensor4Inner_self_eq_norm_sq]
    simp [W, hV_inner]
  have hU₁W : tensor4Inner U₁ W = 0 := by
    rw [tensor4Inner_sum_left]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [tensor4Inner_smul_left, hV_inner ⟨r.1, by omega⟩ ⟨2 * m, by omega⟩]
    have hne : (⟨r.1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * m, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  have hU₂W : tensor4Inner U₂ W = 0 := by
    rw [tensor4Inner_sum_left]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [tensor4Inner_smul_left, hV_inner ⟨s.1, by omega⟩ ⟨2 * m, by omega⟩]
    have hne : (⟨s.1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * m, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  have hU₁_norm : ‖U₁‖ ^ 2 = ‖M₀₁‖ ^ 2 := by
    have hv_sub : ∀ r s : Fin (2 * m),
        tensor4Inner (V ⟨r.1, by omega⟩) (V ⟨s.1, by omega⟩) = if r = s then 1 else 0 := by
      intro r s
      rw [hV_inner]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : (⟨r.1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨s.1, by omega⟩ :=
          fun h ↦ hrs (Fin.ext (Fin.mk.inj h))
        simp [hrs, hne]
    rw [norm_sq_sum_orthonormal_slices (fun r : Fin (2 * m) ↦ -M₀₁ r 0)
        (fun r : Fin (2 * m) ↦ V ⟨r.1, by omega⟩) hv_sub,
      frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_two, hM₀₁_col1 r]; norm_num [neg_sq]
  have hU₂_norm : ‖U₂‖ ^ 2 = ‖M₁₀‖ ^ 2 := by
    have hv_sub : ∀ r s : Fin (2 * m),
        tensor4Inner (V ⟨r.1, by omega⟩) (V ⟨s.1, by omega⟩) = if r = s then 1 else 0 := by
      intro r s
      rw [hV_inner]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : (⟨r.1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨s.1, by omega⟩ :=
          fun h ↦ hrs (Fin.ext (Fin.mk.inj h))
        simp [hrs, hne]
    rw [norm_sq_sum_orthonormal_slices (fun s : Fin (2 * m) ↦ -M₁₀ 0 s)
        (fun s : Fin (2 * m) ↦ V ⟨s.1, by omega⟩) hv_sub,
      frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two]
    have h0 : (∑ j : Fin (2 * m), M₁₀ 1 j ^ 2) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hM₁₀_row1 s, sq, zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [neg_sq]
  have hα_sq : α ^ 2 = ‖M₁₁‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hM₁₁_01, hM₁₁_10, hM₁₁_11]
    simp [α]
  let ψ := psiUnfold4 J₁ J₂ K₁ K₂ ℝ
  let ψsq := psiUnfold4 J₁ J₂ J₁ J₂ ℝ
  have hpsi_res : ψsq (extGlobalLyapRes A B m Y) =
      ψ U₁ * (ψ W)ᵀ + ψ W * (ψ U₂)ᵀ + α • (ψ W * (ψ W)ᵀ) := by
    rw [hres_decomp, map_add, map_add, map_smul, psiUnfold4_mul, psiUnfold4_mul,
      psiUnfold4_mul, psiUnfold4_transpose, psiUnfold4_transpose]
  have hsq_le : ‖extGlobalLyapRes A B m Y‖ ^ 2 ≤ ‖M₀₁‖ ^ 2 + ‖M₁₀‖ ^ 2 + ‖M₁₁‖ ^ 2 := by
    rw [← psiUnfold4_norm (extGlobalLyapRes A B m Y)]
    change ‖ψsq (extGlobalLyapRes A B m Y)‖ ^ 2 ≤ _
    rw [hpsi_res, ← hU₁_norm, ← hU₂_norm, ← hα_sq,
      ← psiUnfold4_norm U₁, ← psiUnfold4_norm U₂]
    refine norm_sq_rankTwoResidual_le (ψ W) (ψ U₁) (ψ U₂) α ?_ ?_ ?_
    · rw [psiUnfold4_norm]; exact hW_norm
    · rw [psiUnfold4_tensor4Inner]; exact hU₁W
    · rw [psiUnfold4_tensor4Inner]; exact hU₂W
  exact (Real.le_sqrt_of_sq_le hsq_le)

/-- **Theorem 1 (`\label{theo_tensor_ext}`, symmetric `Y` form)**:
when `Yᵀ = Y`, the residual satisfies
`‖ℛ_m‖ ≤ √(2 * ‖T_m Y E_m T_{m+1,m}ᵀ‖² + ‖T_{m+1,m} E_mᵀ Y E_m T_{m+1,m}ᵀ‖²)`. -/
theorem extGlobalLyap_res_norm_le_symm {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    {Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hY_symm : Yᵀ = Y)
    (hY : Y - tegaT A B m * Y * (tegaT A B m)ᵀ =
      extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) :
    let M₀₁ := tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
    let M₁₁ := tegaTSubBlock A B m * (tegaE m)ᵀ * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
    ‖extGlobalLyapRes A B m Y‖ ≤
      Real.sqrt (2 * ‖M₀₁‖ ^ 2 + ‖M₁₁‖ ^ 2) := by
  have hgen := extGlobalLyap_res_norm_le hA B hm hω hh hY
  dsimp only at hgen ⊢
  have hM_tr : (tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ)ᵀ =
      tegaTSubBlock A B m * (tegaE m)ᵀ * Y * (tegaT A B m)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hY_symm, Matrix.mul_assoc]
  have hnorm_tr : ‖tegaTSubBlock A B m * (tegaE m)ᵀ * Y * (tegaT A B m)ᵀ‖ =
      ‖tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ‖ := by
    rw [← hM_tr, Matrix.frobenius_norm_transpose]
  rwa [hnorm_tr, show ∀ x y : ℝ, x ^ 2 + x ^ 2 + y ^ 2 = 2 * x ^ 2 + y ^ 2 from
    fun _ _ ↦ by ring] at hgen

/-- **Theorem 1 (`\label{theo_tensor_ext}`, spectral form)**: when `T_m` satisfies pairwise
eigenvalue non-resonance `∀ μ ν ∈ spec(T_m), μ * ν ≠ 1`, any solution `Y` to
`Y - T_m Y T_mᵀ = B_m B_mᵀ` is automatically symmetric and satisfies the repaired Theorem 1 bound.
-/
theorem extGlobalLyap_res_norm_le_of_eig {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    (hspec : ∀ μ ν : ℂ, μ ∈ spectrum ℂ ((tegaT A B m).map Complex.ofRealHom) →
      ν ∈ spectrum ℂ ((tegaT A B m).map Complex.ofRealHom) → μ * ν ≠ 1)
    {Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hY : Y - tegaT A B m * Y * (tegaT A B m)ᵀ =
      extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) :
    let M₀₁ := tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
    let M₁₁ := tegaTSubBlock A B m * (tegaE m)ᵀ * Y * tegaE m * (tegaTSubBlock A B m)ᵀ
    ‖extGlobalLyapRes A B m Y‖ ≤
      Real.sqrt (2 * ‖M₀₁‖ ^ 2 + ‖M₁₁‖ ^ 2) := by
  have hQ_symm : (extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ)ᵀ =
      extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact extGlobalLyap_res_norm_le_symm hA B hm hω hh
    (matrix_discreteLyapunov_transpose_eq_self (tegaT A B m) hspec hQ_symm hY) hY

/-! ### 3. Algorithm 3 SVD Truncation Bounds and Witness -/

private noncomputable def svdTruncCols {n r : ℕ} (hr : r ≤ n)
    (U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (U : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩

private noncomputable def svdTruncDiag {n r : ℕ} (hr : r ≤ n) (σ : Fin n → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun j ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩

private lemma svd_sub_trunc_eq {m r : ℕ} (hr : r ≤ 2 * m)
    (P Q : Matrix.unitaryGroup (Fin (2 * m)) ℝ) (σ : Fin (2 * m) → ℝ) :
    (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) * Matrix.diagonal σ *
        (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ -
        svdTruncCols hr P * svdTruncDiag hr σ * (svdTruncCols hr Q)ᵀ =
      (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) *
        Matrix.diagonal (fun j : Fin (2 * m) ↦ if r ≤ (j : ℕ) then σ j else 0) *
        (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    svdTruncCols, svdTruncDiag, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have htrunc : (∑ j : Fin (2 * m), if (j : ℕ) < r then
        (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i j * σ j *
          (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) k j else 0) =
      ∑ j : Fin r, (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i
        ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
        σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
        (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) k ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (j : Fin (2 * m)) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun (j : Fin r) _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.isLt hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← htrunc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < r
  · have hge : ¬ r ≤ (j : ℕ) := by omega
    simp [hj, hge]
  · have hge : r ≤ (j : ℕ) := by omega
    simp [hj, hge]

/-- **Algorithm 3 SVD rank-truncation error bound (general `K₁, K₂`)**:
given an SVD `Y = P diag(σ) Qᵀ` with `0 ≤ σ` and rank-`r` truncation `𝒵_1, 𝒵_2`,
`‖𝒳_m - 𝒵_1 * 𝒵_2ᵀ‖ ≤ ∑_{r ≤ j} σ_j` whenever `𝒱̃_{2m}ᵀ ⋄ 𝒱̃_{2m} = 1`. -/
theorem extGlobalLyap_svd_factor_norm_le {J₁ J₂ K₁ K₂ m r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (hV : diamondProd (tegaBasis A B m) (tegaBasis A B m) = 1)
    (P Q : Matrix.unitaryGroup (Fin (2 * m)) ℝ) (σ : Fin (2 * m) → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hr : r ≤ 2 * m)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hY : Y = (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) * Matrix.diagonal σ *
      (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ) :
    let P_r : Matrix (Fin (2 * m)) (Fin r) ℝ :=
      Matrix.of fun i j ↦
        (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
    let Q_r : Matrix (Fin (2 * m)) (Fin r) ℝ :=
      Matrix.of fun i j ↦
        (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
    let S_half : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun j ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)
    let Z₁ := extGlobalLyapLeftFactor A B m P_r S_half
    let Z₂ := extGlobalLyapRightFactor A B m Q_r S_half
    ‖extGlobalLyapApprox A B m Y - Z₁ * Z₂ᵀ‖ ≤
      ∑ j : Fin (2 * m), if r ≤ (j : ℕ) then σ j else 0 := by
  intro P_r Q_r S_half Z₁ Z₂
  let Sigma_r := svdTruncDiag hr σ
  let V := tegaBasis A B m
  let I : Tensor4 K₁ K₂ K₁ K₂ ℝ := 1
  have hS : S_half * S_half = Sigma_r := by
    rw [Matrix.diagonal_mul_diagonal]
    ext j k
    simp only [Sigma_r, svdTruncDiag, Matrix.diagonal_apply]
    split_ifs with hjk
    · exact Real.mul_self_sqrt (hσ _)
    · rfl
  have hZ : Z₁ * Z₂ᵀ = extGlobalLyapApprox A B m (P_r * Sigma_r * Q_rᵀ) := by
    dsimp only [Z₁, Z₂]
    rw [extGlobalLyapLeftFactor_mul_transpose, hS]
  let Δ := Y - P_r * Sigma_r * Q_rᵀ
  have hΔ_eq : Δ = (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) *
      Matrix.diagonal (fun j : Fin (2 * m) ↦ if r ≤ (j : ℕ) then σ j else 0) *
      (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ := by
    dsimp only [Δ]; rw [hY]
    exact svd_sub_trunc_eq hr P Q σ
  let pCol : Fin (2 * m) → Matrix (Fin (2 * m)) (Fin 1) ℝ :=
    fun j ↦ Matrix.of fun i _ ↦ (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i j
  let qCol : Fin (2 * m) → Matrix (Fin (2 * m)) (Fin 1) ℝ :=
    fun j ↦ Matrix.of fun i _ ↦ (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i j
  have hpCol_norm : ∀ j : Fin (2 * m), ‖pCol j‖ = 1 := fun j ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, frobenius_norm_sq_eq_sum_sq]
    have hPtP := Matrix.mem_unitaryGroup_iff'.mp P.2
    have hjj := congr_fun (congr_fun hPtP j) j
    simpa [pCol, Matrix.star_eq_conjTranspose, Matrix.mul_apply, sq] using hjj
  have hqCol_norm : ∀ j : Fin (2 * m), ‖qCol j‖ = 1 := fun j ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, frobenius_norm_sq_eq_sum_sq]
    have hQtQ := Matrix.mem_unitaryGroup_iff'.mp Q.2
    have hjj := congr_fun (congr_fun hQtQ j) j
    simpa [qCol, Matrix.star_eq_conjTranspose, Matrix.mul_apply, sq] using hjj
  have hΔ_sum : Δ = ∑ j : Fin (2 * m),
      (if r ≤ (j : ℕ) then σ j else 0) • (pCol j * (qCol j)ᵀ) := by
    rw [hΔ_eq]
    ext i k
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, pCol, qCol,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hdiff_eq : extGlobalLyapApprox A B m Y - Z₁ * Z₂ᵀ =
      ∑ j : Fin (2 * m), (if r ≤ (j : ℕ) then σ j else 0) •
        ((V * circledast (pCol j) I) * (V * circledast (qCol j) I)ᵀ) := by
    rw [hZ, extGlobalLyapApprox_def, extGlobalLyapApprox_def]
    have hsub_circ : circledast Y I - circledast (P_r * Sigma_r * Q_rᵀ) I =
        circledast Δ I := by
      have hcn : circledast (-(P_r * Sigma_r * Q_rᵀ)) I =
          -circledast (P_r * Sigma_r * Q_rᵀ) I := by
        simpa using circledast_smul_left (-1 : ℝ) (P_r * Sigma_r * Q_rᵀ) I
      rw [sub_eq_add_neg, ← hcn, ← circledast_add_left, ← sub_eq_add_neg]
    have hdiff_circ : V * circledast Y I * Vᵀ - V * circledast (P_r * Sigma_r * Q_rᵀ) I * Vᵀ =
        V * circledast Δ I * Vᵀ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub_circ]
    rw [hdiff_circ, hΔ_sum, rowBlockSeq_mul_circledast_mul_transpose]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (∑ x : Fin (2 * m), ∑ y : Fin (2 * m),
          ((if r ≤ (j : ℕ) then σ j else 0) * (pCol j * (qCol j)ᵀ) x y) •
            (rowBlockSlice V x * (rowBlockSlice V y)ᵀ))
          = (if r ≤ (j : ℕ) then σ j else 0) •
              (∑ x : Fin (2 * m), ∑ y : Fin (2 * m), (pCol j * (qCol j)ᵀ) x y •
                (rowBlockSlice V x * (rowBlockSlice V y)ᵀ)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [smul_smul]
      _ = (if r ≤ (j : ℕ) then σ j else 0) •
            (V * circledast (pCol j * (qCol j)ᵀ) I * Vᵀ) := by
            rw [rowBlockSeq_mul_circledast_mul_transpose]
      _ = (if r ≤ (j : ℕ) then σ j else 0) •
            ((V * circledast (pCol j) I) * (V * circledast (qCol j) I)ᵀ) := by
            have h1 : Iᵀ = I := Matrix.transpose_one
            dsimp only [I]
            rw [circledast_mul_one, Matrix.transpose_mul, circledast_transpose, h1]
            simp only [Matrix.mul_assoc]; rfl
  have hnn : ∀ j : Fin (2 * m), 0 ≤ (if r ≤ (j : ℕ) then σ j else 0) := fun j ↦ by
    split_ifs <;> [exact hσ j; exact le_rfl]
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hnn j)]
  refine (mul_le_mul_of_nonneg_left ?_ (hnn j)).trans_eq (mul_one _)
  refine (norm_tensor4_mul_le _ _).trans ?_
  rw [Matrix.frobenius_norm_transpose]
  have h1 : ‖V * circledast (pCol j) I‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_rowBlockSeq_mul_circledast hV,
      hpCol_norm j, one_pow]
  have h2 : ‖V * circledast (qCol j) I‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_rowBlockSeq_mul_circledast hV,
      hqCol_norm j, one_pow]
  rw [h1, h2, one_mul]

/-- **Exact Frobenius isometry for SVD truncation when `K₁ = K₂ = 1`**:
when `K₁ = K₂ = 1` and `𝒱̃_{2m}ᵀ ⋄ 𝒱̃_{2m} = 1`, `𝒱̃_{2m}ᵀ * 𝒱̃_{2m} = 1`, yielding
`‖𝒳_m - 𝒵_1 * 𝒵_2ᵀ‖ = ‖Y - P_r Σ_r Q_rᵀ‖ = √(∑_{r ≤ j} σ_j²)`. -/
theorem extGlobalLyap_svd_factor_norm_eq_of_dim_one {J₁ J₂ m r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ 1 1 ℝ)
    (hV : diamondProd (tegaBasis A B m) (tegaBasis A B m) = 1)
    (P Q : Matrix.unitaryGroup (Fin (2 * m)) ℝ) (σ : Fin (2 * m) → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hr : r ≤ 2 * m)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hY : Y = (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) * Matrix.diagonal σ *
      (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ) :
    let P_r : Matrix (Fin (2 * m)) (Fin r) ℝ :=
      Matrix.of fun i j ↦
        (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
    let Q_r : Matrix (Fin (2 * m)) (Fin r) ℝ :=
      Matrix.of fun i j ↦
        (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
    let Sigma_r : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun j ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
    let S_half : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun j ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)
    let Z₁ := extGlobalLyapLeftFactor A B m P_r S_half
    let Z₂ := extGlobalLyapRightFactor A B m Q_r S_half
    ‖extGlobalLyapApprox A B m Y - Z₁ * Z₂ᵀ‖ = ‖Y - P_r * Sigma_r * Q_rᵀ‖ ∧
    ‖Y - P_r * Sigma_r * Q_rᵀ‖ =
      Real.sqrt (∑ j : Fin (2 * m), if r ≤ (j : ℕ) then σ j ^ 2 else 0) := by
  intro P_r Q_r Sigma_r S_half Z₁ Z₂
  let V := tegaBasis A B m
  let I1 : Tensor4 1 1 1 1 ℝ := 1
  have hVtV : Vᵀ * V = 1 := rowBlockSeq_transpose_mul_self_of_dim_one hV
  have hS : S_half * S_half = Sigma_r := by
    rw [Matrix.diagonal_mul_diagonal]
    ext j k
    simp only [Sigma_r, Matrix.diagonal_apply]
    split_ifs with hjk
    · exact Real.mul_self_sqrt (hσ _)
    · rfl
  have hZ : Z₁ * Z₂ᵀ = extGlobalLyapApprox A B m (P_r * Sigma_r * Q_rᵀ) := by
    dsimp only [Z₁, Z₂]
    rw [extGlobalLyapLeftFactor_mul_transpose, hS]
  let Δ := Y - P_r * Sigma_r * Q_rᵀ
  have hsub_circ : circledast Y I1 - circledast (P_r * Sigma_r * Q_rᵀ) I1 = circledast Δ I1 := by
    have hcn : circledast (-(P_r * Sigma_r * Q_rᵀ)) I1 =
        -circledast (P_r * Sigma_r * Q_rᵀ) I1 := by
      simpa using circledast_smul_left (-1 : ℝ) (P_r * Sigma_r * Q_rᵀ) I1
    rw [sub_eq_add_neg, ← hcn, ← circledast_add_left, ← sub_eq_add_neg]
  have hdiff_eq : extGlobalLyapApprox A B m Y - Z₁ * Z₂ᵀ = V * circledast Δ I1 * Vᵀ := by
    rw [hZ, extGlobalLyapApprox_def, extGlobalLyapApprox_def, ← Matrix.sub_mul, ← Matrix.mul_sub,
      hsub_circ]
  have hcirc_norm : ‖circledast Δ I1‖ = ‖Δ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_sq,
      frobenius_norm_sq_eq_sum_sq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [← (finProdFinEquiv (m := 2 * m) (n := 1)).sum_comp]
    simp_rw [← (finProdFinEquiv (m := 2 * m) (n := 1)).sum_comp, Fintype.sum_prod_type,
      Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [circledast_apply]
    simp [I1]
  have hisom : ‖V * circledast Δ I1 * Vᵀ‖ = ‖Δ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hcirc_norm, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
    have h1 : V * ((circledast Δ I1)ᵀ * (Vᵀ * (V * (circledast Δ I1 * Vᵀ)))) =
        V * ((circledast Δ I1)ᵀ * circledast Δ I1) * Vᵀ := by
      simp only [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hVtV, Matrix.one_mul]
  refine ⟨hdiff_eq ▸ hisom, ?_⟩
  have hΔ_eq : Δ = (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) *
      Matrix.diagonal (fun j : Fin (2 * m) ↦ if r ≤ (j : ℕ) then σ j else 0) *
      (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ := by
    dsimp only [Δ]; rw [hY]; exact svd_sub_trunc_eq hr P Q σ
  have hPtP : (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ * P = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp P.2
  have hQtQ : (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hΔ_sq : ‖Δ‖ ^ 2 = ∑ j : Fin (2 * m), if r ≤ (j : ℕ) then σ j ^ 2 else 0 := by
    rw [hΔ_eq, frobenius_norm_sq_mul_orthogonal hPtP (by simpa using hQtQ),
      frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · by_cases hj : r ≤ (j : ℕ) <;> simp [hj]
    · intro k _ hkj; simp [hkj.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [← hΔ_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Non-diagonal Schur-stable witness for Section 5.1 (Theorem 1 & Algorithm 3)**:
on `J₁ = 4, J₂ = 1, K₁ = 1, K₂ = 1, m = 1`, `A = (1/4) • P₄` is invertible and Schur stable,
satisfies all TEGA non-breakdown hypotheses, has unique symmetric reduced solution
`Y = ![![1, 0], ![0, 0]]`, satisfies the Galerkin orthogonality condition, obeys Theorem 1 with
`‖ℛ_1‖ = 1/4`, and admits exact rank-1 SVD factors `𝒵_1, 𝒵_2` (`dtol = 1/2`). -/
theorem extGlobalLyap_witness :
    ∃ (A : Tensor4 4 1 4 1 ℝ) (B : Tensor4 4 1 1 1 ℝ) (Y : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧
      A.IsSchurStable ∧
      0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 ∧
      (∀ r < 1, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) ∧
      Yᵀ = Y ∧
      (Y - tegaT A B 1 * Y * (tegaT A B 1)ᵀ =
        extGlobalLyapRHS A B 1 * (extGlobalLyapRHS A B 1)ᵀ) ∧
      diamondProd (tegaBasis A B 1) (extGlobalLyapRes A B 1 Y * tegaBasis A B 1) = 0 ∧
      ‖extGlobalLyapRes A B 1 Y‖ ≤
        Real.sqrt (2 * ‖tegaT A B 1 * Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ‖ ^ 2 +
          ‖tegaTSubBlock A B 1 * (tegaE 1)ᵀ * Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ‖ ^ 2) ∧
      (∃ (P Q : Matrix.unitaryGroup (Fin 2) ℝ) (σ : Fin 2 → ℝ)
          (r : ℕ) (hr : r ≤ 2),
          (∀ i, 0 ≤ σ i) ∧
          Y = (P : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal σ *
            (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ∧
          (∀ i : Fin 2, (i : ℕ) < r ↔ (1 / 2 : ℝ) ≤ σ i) ∧
          let P_r : Matrix (Fin 2) (Fin r) ℝ :=
            Matrix.of fun i j ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
          let Q_r : Matrix (Fin 2) (Fin r) ℝ :=
            Matrix.of fun i j ↦ (Q : Matrix (Fin 2) (Fin 2) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
          let S_half : Matrix (Fin r) (Fin r) ℝ :=
            Matrix.diagonal fun j ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)
          ‖extGlobalLyapApprox A B 1 Y -
              extGlobalLyapLeftFactor A B 1 P_r S_half *
                (extGlobalLyapRightFactor A B 1 Q_r S_half)ᵀ‖ ≤
            ∑ j : Fin 2, if r ≤ (j : ℕ) then σ j else 0) := by
  let P4 : Tensor4 4 1 4 1 ℝ := Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (1 : ℝ) else 0
  let P4inv : Tensor4 4 1 4 1 ℝ := Matrix.of fun i j ↦ if i.1 + 1 = j.1 then (1 : ℝ) else 0
  have hP4_mul : ∀ {K₁ K₂ : ℕ} (X : Matrix (Fin 4 × Fin 1) (Fin K₁ × Fin K₂) ℝ)
      (i : Fin 4) (j : Fin K₁ × Fin K₂),
      (P4 * X) (i, (0 : Fin 1)) j = X (i - 1, (0 : Fin 1)) j := by
    intro K₁ K₂ X i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [Fin.sum_univ_one]
    rw [Finset.sum_eq_single (i - 1)]
    · simp [P4]
    · intro x _ hx
      have hne : i ≠ x + 1 := fun h ↦ hx (by subst h; exact (add_sub_cancel_right x 1).symm)
      simp [P4, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hP4inv_mul : ∀ {K₁ K₂ : ℕ} (X : Matrix (Fin 4 × Fin 1) (Fin K₁ × Fin K₂) ℝ)
      (i : Fin 4) (j : Fin K₁ × Fin K₂),
      (P4inv * X) (i, (0 : Fin 1)) j = X (i + 1, (0 : Fin 1)) j := by
    intro K₁ K₂ X i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [Fin.sum_univ_one]
    rw [Finset.sum_eq_single (i + 1)]
    · simp [P4inv]
    · intro x _ hx; simp [P4inv, show i + 1 ≠ x from fun h ↦ hx h.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hPPinv : P4 * P4inv = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂; obtain rfl : j₂ = 0 := Fin.eq_zero j₂
    rw [hP4_mul]; simp only [P4inv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
    by_cases h : i₁ = j₁
    · subst h; simp [sub_add_cancel]
    · simp [h]
  have hPinvP : P4inv * P4 = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂; obtain rfl : j₂ = 0 := Fin.eq_zero j₂
    rw [hP4inv_mul]; simp only [P4, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
    by_cases h : i₁ = j₁
    · subst h; simp
    · simp [h]
  let A : Tensor4 4 1 4 1 ℝ := (1 / 4 : ℝ) • P4
  have hA : IsUnit A :=
    ⟨⟨A, (4 : ℝ) • P4inv, by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
          one_smul, hPPinv],
        by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
          one_smul, hPinvP]⟩, rfl⟩
  have hAinv : A⁻¹ = (4 : ℝ) • P4inv := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
      one_smul, hPPinv])
  have hAnorm_sq : ‖A‖ ^ 2 = 1 / 4 := by
    simp only [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_four, A, Matrix.smul_apply, P4, Matrix.of_apply, smul_eq_mul]
    norm_num
  have hAnorm_lt : ‖A‖ < 1 := by
    have h1 : ‖A‖ ^ 2 < 1 ^ 2 := by rw [hAnorm_sq]; norm_num
    nlinarith [norm_nonneg A]
  have hpow_le : ∀ k : ℕ, ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ A (k + 1), pow_succ ‖A‖ (k + 1)]
      exact (norm_tensor4_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hSchur : A.IsSchurStable := by
    rw [Matrix.isSchurStable_iff, ← tendsto_add_atTop_iff_nat 1]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hpow_le ?_)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hAnorm_lt).comp
      (tendsto_add_atTop_nat 1)
  let eCol : Fin 4 → Tensor4 4 1 1 1 ℝ := fun k ↦ Matrix.of fun i _ ↦ if i.1 = k then 1 else 0
  let B : Tensor4 4 1 1 1 ℝ := eCol 0
  have heCol_inner : ∀ a b : Fin 4, tensor4Inner (eCol a) (eCol b) = if a = b then 1 else 0 := by
    intro a b
    simp only [tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_one, eCol, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro x _ hx; simp [hx]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have heCol_norm : ∀ a : Fin 4, ‖eCol a‖ = 1 := fun a ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← tensor4Inner_self_eq_norm_sq, heCol_inner a a]
    simp
  have hm1 : (-1 : Fin 4) = 3 := by decide
  have hAe0 : A * eCol 0 = (1 / 4 : ℝ) • eCol 1 := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [show A * eCol 0 = (1 / 4 : ℝ) • (P4 * eCol 0) from Matrix.smul_mul _ _ _]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hP4_mul]; fin_cases i₁ <;> simp [eCol, hm1]
  have hAe3 : A * eCol 3 = (1 / 4 : ℝ) • eCol 0 := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [show A * eCol 3 = (1 / 4 : ℝ) • (P4 * eCol 3) from Matrix.smul_mul _ _ _]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hP4_mul]; fin_cases i₁ <;> simp [eCol, hm1]
  have hAinv_e0 : A⁻¹ * eCol 0 = (4 : ℝ) • eCol 3 := by
    rw [hAinv]
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.smul_mul]; simp only [Matrix.smul_apply, smul_eq_mul]
    change (4 : ℝ) * (P4inv * eCol 0) (i₁, 0) (0, 0) = _
    rw [hP4inv_mul]; fin_cases i₁ <;> simp [eCol]
  have hAinv_e3 : A⁻¹ * eCol 3 = (4 : ℝ) • eCol 2 := by
    rw [hAinv]
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.smul_mul]; simp only [Matrix.smul_apply, smul_eq_mul]
    change (4 : ℝ) * (P4inv * eCol 3) (i₁, 0) (0, 0) = _
    rw [hP4inv_mul]; fin_cases i₁ <;> simp [eCol]
  have hω_val : tegaOmega A B = ![![1, 0], ![0, 4]] := by
    rw [tegaOmega_def, globalQR2R_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    change let q0 := ‖B‖⁻¹ • B
      let r01 := tensor4Inner q0 (A⁻¹ * B)
      ![![‖B‖, r01], ![0, ‖A⁻¹ * B - r01 • q0‖]] = ![![1, 0], ![0, 4]]
    dsimp only [B]
    rw [heCol_norm 0, inv_one, one_smul, hAinv_e0, tensor4Inner_smul_right, heCol_inner 0 3]
    simp only [Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, mul_zero, zero_smul,
      sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), heCol_norm 3, mul_one]
  have hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 := by rw [hω_val]; norm_num
  have hpair0 : tegaPair A B 0 = rowBlock2 (eCol 0) (eCol 3) := by
    rw [tegaPair_zero_eq, globalQR2Q_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only [B]
    rw [heCol_norm 0, inv_one, one_smul, hAinv_e0, tensor4Inner_smul_right, heCol_inner 0 3]
    simp only [Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, mul_zero, zero_smul,
      sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), heCol_norm 3, mul_one,
      smul_smul]
    norm_num
  have hwork0 : tegaWork A B 0 = rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2) := by
    rw [tegaWork_def, hpair0, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, hAe0,
      hAinv_e3]
  have hmgs0 :
      tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0) =
        rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2) := by
    rw [tegaMGSFinalRes_def, show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl, tegaMGSRes_succ,
      tegaMGSCoeff_def]
    simp only [Fin.castSucc_zero, tegaMGSRes_zero]
    rw [hwork0]
    change rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2) -
      tegaPair A B 0 *
        circledast (diamondProd (tegaPair A B 0)
          (rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2))) 1 = _
    rw [hpair0]
    have hdiam : diamondProd (rowBlock2 (eCol 0) (eCol 3))
        (rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2)) = 0 := by
      ext a b; rw [diamondProd_apply]
      fin_cases a <;> fin_cases b <;>
        simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one,
          tensor4Inner_smul_right, heCol_inner]
    have hcirc0 : circledast (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Tensor4 1 1 1 1 ℝ) = 0 := by
      simpa using circledast_smul_left (0 : ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Tensor4 1 1 1 1 ℝ)
    rw [hdiam, hcirc0, Matrix.mul_zero, sub_zero]
  have hh0_val : tegaHSubBlock A B 0 = ![![1 / 4, 0], ![0, 4]] := by
    rw [tegaHSubBlock_def]
    change globalQR2R (tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0)) = _
    rw [hmgs0, globalQR2R_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), heCol_norm 1, mul_one,
      smul_smul, show (1 / 4 : ℝ)⁻¹ * (1 / 4) = 1 by norm_num, one_smul,
      tensor4Inner_smul_right, heCol_inner 1 2]
    simp only [Fin.isValue, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte, mul_zero, zero_smul,
      sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), heCol_norm 2, mul_one]
    rfl
  have hh : ∀ r < 1, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1 := by
    intro r hr; obtain rfl : r = 0 := by omega
    rw [hh0_val]; norm_num
  have hB0 : rowBlockSlice (tegaBasis A B 1) 0 = eCol 0 := by
    rw [rowBlockSlice_tegaBasis]; change rowBlockSlice (tegaPair A B 0) 0 = _
    rw [hpair0, rowBlockSlice_rowBlock2_zero]
  have hB1 : rowBlockSlice (tegaBasis A B 1) 1 = eCol 3 := by
    rw [rowBlockSlice_tegaBasis]; change rowBlockSlice (tegaPair A B 0) 1 = _
    rw [hpair0, rowBlockSlice_rowBlock2_one]
  have hT₁ : tegaT A B 1 = ![![0, 1 / 4], ![0, 0]] := by
    rw [tegaT_def]; ext a b; rw [diamondProd_apply, rowBlockSlice_mul_left]
    fin_cases a <;> fin_cases b <;> dsimp
    · rw [hB0, hAe0, tensor4Inner_smul_right, heCol_inner 0 1]; simp
    · rw [hB0, hB1, hAe3, tensor4Inner_smul_right, heCol_inner 0 0]; simp
    · rw [hB1, hB0, hAe0, tensor4Inner_smul_right, heCol_inner 3 1]; simp
    · rw [hB1, hAe3, tensor4Inner_smul_right, heCol_inner 3 0]; simp
  have hRHS₁ : extGlobalLyapRHS A B 1 = ![![1], ![0]] := by
    rw [(extGlobalLyapRHS_eq A B one_pos hω (fun r hr ↦ by omega)).1, hω_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let Y : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  have hY_symm : Yᵀ = Y := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hY_eq : Y - tegaT A B 1 * Y * (tegaT A B 1)ᵀ =
      extGlobalLyapRHS A B 1 * (extGlobalLyapRHS A B 1)ᵀ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]
    rw [hT₁, hRHS₁]
    fin_cases i <;> fin_cases j <;> simp [Y]
  have hgal := (extGlobalLyap_galerkin_iff_of_dim_one hA B one_pos hω hh Y).mpr hY_eq
  have hbound := extGlobalLyap_res_norm_le_symm hA B one_pos hω hh hY_symm hY_eq
  obtain ⟨P, Q, σ, r, hr, hσ, _, hY_svd, hcut, hZ⟩ :=
    exists_extGlobalLyap_svd_factors (m := 1) A B Y (1 / 2 : ℝ)
  have hV_diam : diamondProd (tegaBasis A B 1) (tegaBasis A B 1) = 1 :=
    tegaBasis_diamond_self A B hω (fun r hr ↦ by omega)
  have hsv_le := extGlobalLyap_svd_factor_norm_le A B hV_diam P Q σ hσ hr Y hY_svd
  exact ⟨A, B, Y, hA, hSchur, hω.1, hω.2, hh, hY_symm, hY_eq, hgal, hbound,
    ⟨P, Q, σ, r, hr, hσ, hY_svd, hcut, hsv_le⟩⟩

end Papers.arxiv_2305_09361
