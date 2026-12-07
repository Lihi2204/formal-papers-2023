module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_09361.DiscreteLyapunovSolvability
public import Papers.arxiv_2305_09361.ExtendedGlobalKrylov

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Extended Tensor Global Krylov Method for Discrete-Time Lyapunov Equations

This module formalizes the projection framework, Galerkin equivalence, exact residual expansion,
and SVD factored approximation of Section 5.1 (Section 5, lines 798–891) of Hamadi,
Jbilou, and Ratnani, *A model reduction method for large-scale linear multidimensional dynamical
systems* (`arXiv:2305.09361`), inside `namespace Papers.arxiv_2305_09361`:

1. **TEGA structural helpers**: `tegaTSubBlock_one_row_eq_zero` showing the bottom row of
   `T_{m+1,m}` vanishes identically, plus `rowBlockSeq_mul_circledast_mul_transpose` and
   `tegaBasis_transpose_mul_self_of_dim_one`.
2. **Extended global Krylov Lyapunov projection**:
   - Approximation `extGlobalLyapApprox`, residual `extGlobalLyapRes`, and reduced right-hand side
     factor `extGlobalLyapRHS` with `extGlobalLyapRHS_eq`.
   - Galerkin orthogonality equivalence `extGlobalLyap_galerkin_iff_of_dim_one` when
     `K₁ = K₂ = 1`.
   - Block-matrix constructor `extBlockMatrix` and exact residual identity `extGlobalLyap_res_eq`
     (lines 853–858 repaired) valid for all `K₁, K₂`.
3. **SVD factored approximation** (Remark 3, Eq. (57), Algorithm 3):
   - Low-rank factors `extGlobalLyapLeftFactor` and `extGlobalLyapRightFactor`, product identity
     `extGlobalLyapLeftFactor_mul_transpose`, and constructive truncated SVD existence
     `exists_extGlobalLyap_svd_factors`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 5.1 (lines
798–891):
* Equations:
  `extGlobalLyapApprox`, `extGlobalLyapRes`, `extGlobalLyapRHS`, `extGlobalLyapRHS_eq`,
  `extGlobalLyap_galerkin_iff_of_dim_one`, `extGlobalLyap_res_eq`.
* Remark & Algorithm 3:
  `extGlobalLyapLeftFactor`, `extGlobalLyapRightFactor`,
  `extGlobalLyapLeftFactor_mul_transpose`, `exists_extGlobalLyap_svd_factors`.

## Formalization Notes

* Line 805 writes `ℐ_{2m}` with mismatched dimensions `K₂ × 2m K₂ × K₁ × 2m K₂` for `ℐ_K`, and
  line 819 labels the first basis tensor slice `𝒱_1^1` with 1-based indexing.
* Line 808 writes `𝒱̃_{2m}ᵀ ⋄ (ℛ_m ⋄ 𝒱̃_{2m}) = 0` using `⋄` instead of `*` inside
  `ℛ_m * 𝒱̃_{2m}`; even after that notation repair, `𝒱̃_{2m}ᵀ ⋄ (ℛ_m * 𝒱̃_{2m}) = 0` is
  equivalent to the reduced Lyapunov equation only when `K₁ = K₂ = 1`.
* Lines 843–847 print `𝒱_{2(m+1)}` for `𝒱_{m+1}` and `ℐ_{2m}` for `ℐ_K`; lines 854–857 drop
  `ᵀ` on `T_{m+1,m}` in the `(1,2)` block, add an extra `ᵀ` on `T_{m+1,m}` in the `(2,1)` block,
  and reverse the minus sign on the `(2,2)` block
  `M₁₁ = -T_{m+1,m} E_mᵀ Y_{2m} E_m T_{m+1,m}ᵀ` (repaired in `extGlobalLyap_res_eq`).
* Line 869 defines `𝒵_2 = ((Σ_r)^{1/2} Q_rᵀ ⊛ ℐ_K) * 𝒱̃_{2m}ᵀ` already transposed while writing
  `𝒵_1 * 𝒵_2ᵀ` in line 867 and Algorithm 3 line 878 (`extGlobalLyapRightFactor` pairs cleanly
  with `𝒵_1 * 𝒵_2ᵀ`).
-/

public section

namespace Papers.arxiv_2305_09361

open scoped Matrix Matrix.Norms.Frobenius

private lemma tensor4Inner_smul_right {J₁ J₂ K₁ K₂ : ℕ}
    (c : ℝ) (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X (c • Y) = c * tensor4Inner X Y := by
  simp only [tensor4Inner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-! ### 1. TEGA Structural Helpers for Section 5.1 -/

private lemma sum_fin_two_mul_succ {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Fin (2 * (m + 1)) → α) :
    (∑ i : Fin (2 * (m + 1)), f i) =
      (∑ i : Fin (2 * m), f ⟨i.1, by omega⟩) +
      (∑ a : Fin 2, f ⟨2 * m + a.1, by omega⟩) := by
  have heq : (∑ i : Fin (2 * (m + 1)), f i) =
      ∑ i : Fin (2 * m + 2), f ⟨i.1, by omega⟩ := by
    rw [← Equiv.sum_comp (finCongr (show 2 * (m + 1) = 2 * m + 2 by omega))]
    refine Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [heq, Fin.sum_univ_add]
  rfl

private lemma rowBlockSlice_tegaBasis_cast {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) (i : Fin (2 * m)) :
    rowBlockSlice (tegaBasis A B (m + 1)) ⟨i.1, by omega⟩ =
      rowBlockSlice (tegaBasis A B m) i := by
  simp only [rowBlockSlice_tegaBasis]

private lemma rowBlockSlice_tegaBasis_tail {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) (a : Fin 2) :
    rowBlockSlice (tegaBasis A B (m + 1)) ⟨2 * m + a.1, by omega⟩ =
      rowBlockSlice (tegaPair A B m) a := by
  simp only [rowBlockSlice_tegaBasis]
  have hdiv : (2 * m + a.1) / 2 = m := by omega
  have ha : (⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a := by
    ext; dsimp; omega
  rw [hdiv, ha]

private lemma tegaTBar_tail_eq_tegaTSubBlock {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ} (hm : 0 < m)
    (a b : Fin 2) :
    tegaTBar A B m ⟨2 * m + a.1, by omega⟩ ⟨2 * (m - 1) + b.1, by omega⟩ =
      tegaTSubBlock A B m a b := by
  rw [tegaTBar_def, tegaTSubBlock_def, diamondProd_apply, diamondProd_apply,
    rowBlockSlice_mul_left, rowBlockSlice_mul_left,
    rowBlockSlice_tegaBasis, rowBlockSlice_tegaBasis]
  have hdiv1 : (2 * m + a.1) / 2 = m := by omega
  have hdiv2 : (2 * (m - 1) + b.1) / 2 = m - 1 := by omega
  have ha : (⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a := by
    ext; dsimp; omega
  have hb : (⟨(2 * (m - 1) + b.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b := by
    ext; dsimp; omega
  rw [hdiv1, hdiv2, ha, hb]

/-- Under invertibility of `A` and non-breakdown of TEGA up to step `m > 0`, the bottom row of
the subdiagonal `2 × 2` block `tegaTSubBlock A B m` vanishes identically:
`tegaTSubBlock A B m 1 0 = 0` and `tegaTSubBlock A B m 1 1 = 0`. -/
theorem tegaTSubBlock_one_row_eq_zero {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    tegaTSubBlock A B m 1 0 = 0 ∧ tegaTSubBlock A B m 1 1 = 0 := by
  have h10 : tegaTSubBlock A B m 1 0 = 0 := by
    have ht := tegaTBar_tail_eq_tegaTSubBlock A B hm 1 0
    simp only [Fin.val_zero, Fin.val_one, add_zero] at ht
    rw [← ht, tegaTBar_even_col hA B hω hh ⟨2 * m + 1, by omega⟩ (m - 1) (by omega)]
    rw [tegaHBar_apply]
    dsimp only
    have hdiv1 : (2 * m + 1) / 2 = m := by omega
    have hmod1 : (2 * m + 1) % 2 = 1 := by omega
    have hdiv2 : (2 * (m - 1)) / 2 = m - 1 := by omega
    have hmod2 : (2 * (m - 1)) % 2 = 0 := by omega
    simp only [hdiv1, hdiv2, hmod1, hmod2]
    split_ifs with hle _
    · omega
    · rw [tegaHSubBlock_def]; exact globalQR2R_one_zero _
    · omega
  refine ⟨h10, ?_⟩
  have ht11 := tegaTBar_tail_eq_tegaTSubBlock A B hm 1 1
  simp only [Fin.val_one] at ht11
  rw [← ht11]
  rcases Nat.eq_or_lt_of_le hm with rfl | hm1
  · have hfirst := tegaTBar_first_odd_col hA B hm hω hh ⟨2 * 1 + 1, by omega⟩
    have hidx_c : (⟨2 * (1 - 1) + 1, by omega⟩ : Fin (2 * 1)) = ⟨1, by omega⟩ := rfl
    rw [hidx_c, hfirst]
    have hbar : tegaHBar A B 1 ⟨2 * 1 + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
      rw [tegaHBar_apply]
      dsimp only
      split_ifs with hle hp
      · omega
      · rw [tegaHSubBlock_def]
        exact globalQR2R_one_zero _
      · rfl
    rw [hbar]; simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
    subst hk
    have hodd := tegaTBar_odd_col_succ hA B hω hh ⟨2 * (k + 2) + 1, by omega⟩ k (by omega)
    have hidx_c : (⟨2 * (k + 2 - 1) + 1, by omega⟩ : Fin (2 * (k + 2))) =
        ⟨2 * k + 3, by omega⟩ := by ext; dsimp; omega
    rw [hidx_c, hodd]
    have hneq : (2 * (k + 2) + 1 : ℕ) ≠ 2 * k + 1 := by omega
    have horth_pair : diamondProd (tegaPair A B (k + 2)) (tegaBasis A B (k + 2)) = 0 := by
      ext a c
      rw [diamondProd_apply, rowBlockSlice_tegaBasis]
      have hd := tegaPair_diamond A B hω hh (k + 2) (c.1 / 2) le_rfl (by omega)
      have hne : k + 2 ≠ c.1 / 2 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))] at hd
      simpa [diamondProd_apply] using congr_fun (congr_fun hd a) ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩
    have horth_pair_self : diamondProd (tegaPair A B (k + 2)) (tegaPair A B (k + 2)) = 1 := by
      simpa using tegaPair_diamond A B hω hh (k + 2) (k + 2) le_rfl le_rfl
    have hdiam_dec := congrArg (diamondProd (tegaPair A B (k + 2)))
      ((tega_decomp hA B hω hh).2 hm)
    rw [diamondProd_add_right, diamondProd_mul_circledast, diamondProd_mul_circledast,
      horth_pair, horth_pair_self, Matrix.zero_mul, Matrix.one_mul, zero_add] at hdiam_dec
    have hsum : (∑ s : Fin (2 * k + 3),
        tegaTBar A B (k + 2) ⟨2 * (k + 2) + 1, by omega⟩ ⟨s.1, by omega⟩ *
          tegaHBar A B (k + 2) ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases lt_or_eq_of_le (show s.1 ≤ 2 * k + 2 by omega) with hs | hs
      · have ht_eq : tegaTBar A B (k + 2) ⟨2 * (k + 2) + 1, by omega⟩ ⟨s.1, by omega⟩ =
            diamondProd (tegaPair A B (k + 2)) (A * tegaBasis A B (k + 2)) 1
              ⟨s.1, by omega⟩ := by
          rw [tegaTBar_def, diamondProd_apply, diamondProd_apply, rowBlockSlice_tegaBasis,
            rowBlockSlice_mul_left]
          have hdiv1 : (2 * (k + 2) + 1) / 2 = k + 2 := by omega
          have h1 : (⟨(2 * (k + 2) + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 := by
            ext; dsimp; omega
          rw [hdiv1, h1]
        rw [ht_eq, hdiam_dec, Matrix.mul_apply, Fin.sum_univ_two]
        have he0 : ((tegaE (k + 2))ᵀ 0 ⟨s.1, by omega⟩) = 0 := by
          rw [Matrix.transpose_apply, tegaE_apply]
          simp only [Fin.val_zero, add_zero, ite_eq_right_iff, one_ne_zero, imp_false]
          omega
        have he1 : ((tegaE (k + 2))ᵀ 1 ⟨s.1, by omega⟩) = 0 := by
          rw [Matrix.transpose_apply, tegaE_apply]
          simp only [Fin.val_one, ite_eq_right_iff, one_ne_zero, imp_false]
          omega
        rw [he0, he1]; simp
      · have hseq : (⟨s.1, by omega⟩ : Fin (2 * (k + 2))) =
            ⟨2 * (k + 2 - 1) + 0, by omega⟩ := by ext; dsimp; omega
        have ht10 := tegaTBar_tail_eq_tegaTSubBlock A B hm 1 0
        simp only [Fin.val_one, Fin.val_zero] at ht10
        rw [hseq, ht10, h10, zero_mul]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneq h)), hsum, sub_zero, mul_zero]

/-- Expansion of `X * (C ⊛ ℐ_K) * Zᵀ` into weighted slice outer products
`∑ r, ∑ s, C r s • (X_r * Z_sᵀ)`. -/
theorem rowBlockSeq_mul_circledast_mul_transpose {m n J₁ J₂ K₁ K₂ : ℕ}
    (X : Tensor4 J₁ J₂ K₁ (m * K₂) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (Z : Tensor4 J₁ J₂ K₁ (n * K₂) ℝ) :
    X * circledast C (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) * Zᵀ =
      ∑ r : Fin m, ∑ s : Fin n, C r s • (rowBlockSlice X r * (rowBlockSlice Z s)ᵀ) := by
  have hZ : Zᵀ = rowBlock1Seq (fun s : Fin n ↦ (rowBlockSlice Z s)ᵀ) := by
    rw [rowBlock1Seq_def]
    congr 1
    calc
      Z = rowBlockSeq (rowBlockSlice Z) := (rowBlockSeq_rowBlockSlice Z).symm
      _ = rowBlockSeq (fun s : Fin n ↦ ((rowBlockSlice Z s)ᵀ)ᵀ) := by simp
  conv_lhs =>
    lhs
    rw [← rowBlockSeq_rowBlockSlice X, rowBlockSeq_mul_circledast_one]
  rw [hZ, rowBlockSeq_mul_rowBlock1Seq]
  simp_rw [Matrix.sum_mul, Matrix.smul_mul]
  rw [Finset.sum_comm]

private lemma rowBlockSeq_single_mul_transpose {J₁ J₂ K₁ K₂ : ℕ} (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    rowBlockSeq ![B] * (rowBlockSeq ![B])ᵀ = B * Bᵀ := by
  have hZ : (rowBlockSeq ![B])ᵀ = rowBlock1Seq (fun _ : Fin 1 ↦ Bᵀ) := by
    rw [rowBlock1Seq_def]
    congr 1
    ext j ⟨k₁, kp⟩
    have h := finProdFinEquiv.apply_symm_apply kp
    rw [← h]
    rcases finProdFinEquiv.symm kp with ⟨r, k₂⟩
    fin_cases r
    simp [rowBlockSeq_apply]
  rw [hZ, rowBlockSeq_mul_rowBlock1Seq, Fin.sum_univ_one]
  rfl

/-- When `K₁ = K₂ = 1`, `⋄`-orthonormality `diamondProd V V = 1` of a `rowBlockSeq`-shaped
`Tensor4 J₁ J₂ 1 m ℝ` yields full matrix orthogonality `Vᵀ * V = 1`. -/
theorem rowBlockSeq_transpose_mul_self_of_dim_one {m J₁ J₂ : ℕ}
    {V : Tensor4 J₁ J₂ 1 (m * 1) ℝ} (hV : diamondProd V V = 1) :
    Vᵀ * V = 1 := by
  have htr_diam : ∀ (r s : Fin m),
      (Vᵀ * V) ((0 : Fin 1), finProdFinEquiv (r, (0 : Fin 1)))
        ((0 : Fin 1), finProdFinEquiv (s, (0 : Fin 1))) = diamondProd V V r s := by
    intro r s
    rw [diamondProd_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, tensor4Inner_def, Matrix.trace,
      Matrix.diag_apply, rowBlockSlice_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  ext ⟨k₁, kp⟩ ⟨i₁, ip⟩
  obtain rfl : k₁ = 0 := Fin.eq_zero k₁
  obtain rfl : i₁ = 0 := Fin.eq_zero i₁
  rw [← finProdFinEquiv.apply_symm_apply kp, ← finProdFinEquiv.apply_symm_apply ip]
  rcases finProdFinEquiv.symm kp with ⟨r, k₂⟩
  rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
  obtain rfl : k₂ = 0 := Fin.eq_zero k₂
  obtain rfl : i₂ = 0 := Fin.eq_zero i₂
  rw [htr_diam, hV]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs, show finProdFinEquiv (r, (0 : Fin 1)) ≠ finProdFinEquiv (s, (0 : Fin 1)) from
      fun h ↦ hrs (congrArg Prod.fst (finProdFinEquiv.injective h)), Prod.ext_iff]

/-! ### 2. Extended Global Krylov Lyapunov Approximation, Galerkin Condition, and Residual -/

/-- Extended global Krylov Lyapunov approximation `𝒳_m = 𝒱̃_{2m} * (Y ⊛ ℐ_K) * 𝒱̃_{2m}ᵀ`. -/
noncomputable def extGlobalLyapApprox {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  tegaBasis A B m * circledast Y (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) * (tegaBasis A B m)ᵀ

theorem extGlobalLyapApprox_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    extGlobalLyapApprox A B m Y =
      tegaBasis A B m * circledast Y (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) * (tegaBasis A B m)ᵀ := by rfl

/-- Residual tensor `ℛ_m = 𝒳_m - 𝒜 * 𝒳_m * 𝒜ᵀ - ℬ * ℬᵀ` of the extended global Krylov
Lyapunov approximation. -/
noncomputable def extGlobalLyapRes {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  extGlobalLyapApprox A B m Y - A * extGlobalLyapApprox A B m Y * Aᵀ - B * Bᵀ

theorem extGlobalLyapRes_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    extGlobalLyapRes A B m Y =
      extGlobalLyapApprox A B m Y - A * extGlobalLyapApprox A B m Y * Aᵀ - B * Bᵀ := by rfl

/-- Projected low-dimensional right-hand factor `B_m = 𝒱̃_{2m}ᵀ ⋄ |ℬ|` in `ℝ^{2m × 1}`. -/
noncomputable def extGlobalLyapRHS {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin 1) ℝ :=
  diamondProd (tegaBasis A B m) (rowBlockSeq ![B])

theorem extGlobalLyapRHS_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    extGlobalLyapRHS A B m = diamondProd (tegaBasis A B m) (rowBlockSeq ![B]) := by rfl

/-- Under `0 < m` and TEGA non-breakdown up to `m - 1`, `B_m = ω₀₀ e₀` and
`|ℬ| = 𝒱̃_{2m} * (B_m ⊛ ℐ_K)`. -/
theorem extGlobalLyapRHS_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m - 1, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    extGlobalLyapRHS A B m =
      Matrix.of (fun (i : Fin (2 * m)) (_ : Fin 1) ↦
        if (i : ℕ) = 0 then tegaOmega A B 0 0 else 0) ∧
    rowBlockSeq ![B] =
      tegaBasis A B m * circledast (extGlobalLyapRHS A B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
  have hqr0 : rowBlock2 B (A⁻¹ * B) =
      tegaPair A B 0 * circledast (tegaOmega A B) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
    have h := globalQR2_mul (W := rowBlock2 B (A⁻¹ * B))
      (by rw [← tegaOmega_def]; exact hω.1) (by rw [← tegaOmega_def]; exact hω.2)
    rwa [← tegaPair_zero_eq A B, ← tegaOmega_def A B] at h
  have hB_slice := congrArg (rowBlockSlice · 0) hqr0
  have hs0 : rowBlockSlice (rowBlock2 B (A⁻¹ * B)) 0 = B := rowBlockSlice_rowBlock2_zero _ _
  have hr0 : rowBlockSlice (tegaPair A B 0 *
      circledast (tegaOmega A B) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) 0 =
      tegaOmega A B 0 0 • rowBlockSlice (tegaPair A B 0) 0 := by
    conv_lhs =>
      rw [← rowBlockSeq_rowBlockSlice (tegaPair A B 0), rowBlockSeq_mul_circledast_one,
        rowBlockSlice_rowBlockSeq, Fin.sum_univ_two]
    have h10 : tegaOmega A B 1 0 = 0 := by
      rw [tegaOmega_def]; exact globalQR2R_one_zero _
    simp [h10]
  rw [hs0, hr0] at hB_slice
  have hV0 : rowBlockSlice (tegaBasis A B m) ⟨0, by omega⟩ = rowBlockSlice (tegaPair A B 0) 0 := by
    simp only [rowBlockSlice_tegaBasis]; rfl
  have hbasis_orth : diamondProd (tegaBasis A B m) (tegaBasis A B m) = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact tegaBasis_diamond_self A B hω (fun r hr ↦ hh r (by omega))
  have hB_eq : B = tegaOmega A B 0 0 • rowBlockSlice (tegaBasis A B m) ⟨0, by omega⟩ := by
    rwa [hV0]
  have hRHS : extGlobalLyapRHS A B m =
      Matrix.of (fun (i : Fin (2 * m)) (_ : Fin 1) ↦
        if (i : ℕ) = 0 then tegaOmega A B 0 0 else 0) := by
    ext i z
    fin_cases z
    rw [extGlobalLyapRHS, diamondProd_apply, rowBlockSlice_rowBlockSeq]
    change tensor4Inner (rowBlockSlice (tegaBasis A B m) i) B = _
    conv_lhs => rhs; rw [hB_eq]
    rw [tensor4Inner_smul_right]
    have hdot := congr_fun (congr_fun hbasis_orth i) ⟨0, by omega⟩
    rw [diamondProd_apply, Matrix.one_apply] at hdot
    rw [hdot]
    by_cases hi : (i : ℕ) = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
      simp [hieq]
    · have hine : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [hine, hi]
  refine ⟨hRHS, ?_⟩
  rw [hRHS]
  let V := tegaBasis A B m
  change rowBlockSeq ![B] = V * circledast (Matrix.of (fun (i : Fin (2 * m)) (_ : Fin 1) ↦
    if (i : ℕ) = 0 then tegaOmega A B 0 0 else 0)) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  conv_rhs => lhs; rw [← rowBlockSeq_rowBlockSlice V]
  rw [rowBlockSeq_mul_circledast_one]
  congr 1
  funext s
  fin_cases s
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * m))]
  · simp only [↓reduceIte]
    change B = _
    exact hB_eq
  · intro r _ hr; simp [show (r : ℕ) ≠ 0 from fun h ↦ hr (Fin.ext h)]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Galerkin orthogonality equivalence when `K₁ = 1` and `K₂ = 1`:
`𝒱̃_{2m}ᵀ ⋄ (ℛ_m * 𝒱̃_{2m}) = 0` holds if and only if `Y` solves the reduced discrete Lyapunov
equation `Y - T_m Y T_mᵀ = B_m B_mᵀ`. -/
theorem extGlobalLyap_galerkin_iff_of_dim_one {J₁ J₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ 1 1 ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    diamondProd (tegaBasis A B m) (extGlobalLyapRes A B m Y * tegaBasis A B m) = 0 ↔
      Y - tegaT A B m * Y * (tegaT A B m)ᵀ =
        extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ := by
  let V := tegaBasis A B m
  let W := tegaPair A B m
  let I1 : Tensor4 1 1 1 1 ℝ := 1
  have hV_diam : diamondProd V V = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact tegaBasis_diamond_self A B hω (fun r hr ↦ hh r (by omega))
  have hWV_diam : diamondProd W V = 0 := by
    ext a c; rw [diamondProd_apply]
    change tensor4Inner (rowBlockSlice W a) (rowBlockSlice (tegaBasis A B m) c) = 0
    simp only [rowBlockSlice_tegaBasis]
    have hd := tegaPair_diamond A B hω hh m (c.1 / 2) le_rfl (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (show m ≠ c.1 / 2 by omega <| h))] at hd
    simpa [diamondProd_apply, W] using
      congr_fun (congr_fun hd a) ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩
  have htr_diam : ∀ {a b : ℕ} (X : Tensor4 J₁ J₂ 1 (a * 1) ℝ) (Z : Tensor4 J₁ J₂ 1 (b * 1) ℝ)
      (r : Fin a) (s : Fin b),
      (Xᵀ * Z) ((0 : Fin 1), finProdFinEquiv (r, (0 : Fin 1)))
        ((0 : Fin 1), finProdFinEquiv (s, (0 : Fin 1))) = diamondProd X Z r s := by
    intro a b X Z r s; rw [diamondProd_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, tensor4Inner_def, Matrix.trace,
      Matrix.diag_apply, rowBlockSlice_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  have hVtV : Vᵀ * V = 1 := rowBlockSeq_transpose_mul_self_of_dim_one hV_diam
  have hWtV : Wᵀ * V = 0 := by
    ext ⟨k₁, kp⟩ ⟨i₁, ip⟩
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : i₁ = 0 := Fin.eq_zero i₁
    rw [← finProdFinEquiv.apply_symm_apply kp, ← finProdFinEquiv.apply_symm_apply ip]
    rcases finProdFinEquiv.symm kp with ⟨a, k₂⟩; rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
    obtain rfl : k₂ = 0 := Fin.eq_zero k₂; obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    rw [htr_diam, hWV_diam]; rfl
  have hAV : A * V = V * circledast (tegaT A B m) I1 +
      W * circledast (tegaTSubBlock A B m * (tegaE m)ᵀ) I1 := (tega_decomp hA B hω hh).2 hm
  have hterm1 : diamondProd V (extGlobalLyapApprox A B m Y * V) = Y := by
    calc diamondProd V (extGlobalLyapApprox A B m Y * V)
        = diamondProd V (V * circledast Y I1 * (Vᵀ * V)) := by
          simp only [extGlobalLyapApprox, V, I1, Matrix.mul_assoc]
      _ = diamondProd V (V * circledast Y I1) := by rw [hVtV, Matrix.mul_one]
      _ = Y := by rw [diamondProd_mul_circledast, hV_diam, Matrix.one_mul]
  have hAVtV : (A * V)ᵀ * V = circledast (tegaT A B m)ᵀ I1 := by
    have h1 : I1ᵀ = I1 := Matrix.transpose_one
    rw [hAV, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      circledast_transpose, circledast_transpose, h1, Matrix.add_mul, Matrix.mul_assoc, hVtV,
      Matrix.mul_one, Matrix.mul_assoc, hWtV, Matrix.mul_zero, add_zero]
  have hterm2 : diamondProd V ((A * extGlobalLyapApprox A B m Y * Aᵀ) * V) =
      tegaT A B m * Y * (tegaT A B m)ᵀ := by
    have hassoc : (A * extGlobalLyapApprox A B m Y * Aᵀ) * V =
        (A * V) * circledast Y I1 * ((A * V)ᵀ * V) := by
      simp only [extGlobalLyapApprox, V, I1, Matrix.mul_assoc, Matrix.transpose_mul]
    rw [hassoc, hAVtV, diamondProd_mul_circledast, diamondProd_mul_circledast, ← tegaT_def]
  have hB_eq : rowBlockSeq ![B] = V * circledast (extGlobalLyapRHS A B m) I1 :=
    (extGlobalLyapRHS_eq A B hm hω (fun r hr ↦ hh r (by omega))).2
  have hBBtV : (B * Bᵀ) * V =
      V * circledast (extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) I1 := by
    ext j ⟨i₁, ip⟩
    obtain rfl : i₁ = 0 := Fin.eq_zero i₁
    rw [← finProdFinEquiv.apply_symm_apply ip]
    rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    have hLHS : ((B * Bᵀ) * V) j ((0 : Fin 1), finProdFinEquiv (s, (0 : Fin 1))) =
        B j (0, 0) * extGlobalLyapRHS A B m s 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]; congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, extGlobalLyapRHS, diamondProd_apply,
        tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
        rowBlockSlice_apply, V]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [rowBlockSeq_apply, Matrix.cons_val_zero, mul_comm]
    have hB0 : B j ((0 : Fin 1), (0 : Fin 1)) =
        (V * circledast (extGlobalLyapRHS A B m) I1) j
          ((0 : Fin 1), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) := by
      rw [← hB_eq, rowBlockSeq_apply, Matrix.cons_val_zero]
    have hRHS_entry :
        (V * circledast (extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) I1) j
          ((0 : Fin 1), finProdFinEquiv (s, (0 : Fin 1))) =
        (V * circledast (extGlobalLyapRHS A B m) I1) j
          ((0 : Fin 1), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) *
          extGlobalLyapRHS A B m s 0 := by
      rw [circledast_mul_one, ← Matrix.mul_assoc, ← hB_eq, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      rw [Finset.sum_eq_single (0 : Fin (1 * 1))]
      · change rowBlockSeq ![B] j ((0 : Fin 1), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) *
            circledast (extGlobalLyapRHS A B m)ᵀ 1
              ((0 : Fin 1), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)))
              ((0 : Fin 1), finProdFinEquiv (s, (0 : Fin 1))) =
          rowBlockSeq ![B] j ((0 : Fin 1), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) *
            extGlobalLyapRHS A B m s 0
        rw [circledast_apply]; simp [Matrix.transpose_apply]
      · intro y _ hy; exfalso; exact hy (Fin.ext (by omega))
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hLHS, hB0, hRHS_entry]
  have hterm3 : diamondProd V ((B * Bᵀ) * V) =
      extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ := by
    rw [hBBtV, diamondProd_mul_circledast, hV_diam, Matrix.one_mul]
  have hgal : diamondProd V (extGlobalLyapRes A B m Y * V) =
      Y - tegaT A B m * Y * (tegaT A B m)ᵀ -
        extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ := by
    rw [extGlobalLyapRes, Matrix.sub_mul, Matrix.sub_mul, diamondProd_sub_right,
      diamondProd_sub_right, hterm1, hterm2, hterm3]
  rw [hgal, sub_eq_zero]

/-- Block-matrix constructor assembling `2 × 2` blocks of sizes `(2m, 2)` into a square
`2(m + 1) × 2(m + 1)` matrix. -/
def extBlockMatrix {m : ℕ}
    (B₀₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B₀₁ : Matrix (Fin (2 * m)) (Fin 2) ℝ)
    (B₁₀ : Matrix (Fin 2) (Fin (2 * m)) ℝ)
    (B₁₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 * m then
      if hj : j.1 < 2 * m then B₀₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else B₀₁ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
    else
      if hj : j.1 < 2 * m then B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
      else B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1 - 2 * m, by omega⟩

theorem extBlockMatrix_def {m : ℕ}
    (B₀₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B₀₁ : Matrix (Fin (2 * m)) (Fin 2) ℝ)
    (B₁₀ : Matrix (Fin 2) (Fin (2 * m)) ℝ)
    (B₁₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    extBlockMatrix B₀₀ B₀₁ B₁₀ B₁₁ = Matrix.of fun i j ↦
      if hi : i.1 < 2 * m then
        if hj : j.1 < 2 * m then B₀₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else B₀₁ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
      else
        if hj : j.1 < 2 * m then B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
        else B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1 - 2 * m, by omega⟩ := by rfl

@[simp]
theorem extBlockMatrix_apply {m : ℕ}
    (B₀₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B₀₁ : Matrix (Fin (2 * m)) (Fin 2) ℝ)
    (B₁₀ : Matrix (Fin 2) (Fin (2 * m)) ℝ)
    (B₁₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin (2 * (m + 1))) :
    extBlockMatrix B₀₀ B₀₁ B₁₀ B₁₁ i j =
      if hi : i.1 < 2 * m then
        if hj : j.1 < 2 * m then B₀₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else B₀₁ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
      else
        if hj : j.1 < 2 * m then B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
        else B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1 - 2 * m, by omega⟩ := by rfl

private lemma tegaBasis_succ_mul_circledast_extBlockMatrix_mul_transpose {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (B₀₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B₀₁ : Matrix (Fin (2 * m)) (Fin 2) ℝ)
    (B₁₀ : Matrix (Fin 2) (Fin (2 * m)) ℝ)
    (B₁₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    tegaBasis A B (m + 1) *
        circledast (extBlockMatrix B₀₀ B₀₁ B₁₀ B₁₁) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) *
        (tegaBasis A B (m + 1))ᵀ =
      tegaBasis A B m * circledast B₀₀ (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) * (tegaBasis A B m)ᵀ +
      tegaBasis A B m * circledast B₀₁ (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) * (tegaPair A B m)ᵀ +
      tegaPair A B m * circledast B₁₀ (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) * (tegaBasis A B m)ᵀ +
      tegaPair A B m * circledast B₁₁ (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) * (tegaPair A B m)ᵀ := by
  rw [rowBlockSeq_mul_circledast_mul_transpose, rowBlockSeq_mul_circledast_mul_transpose,
    rowBlockSeq_mul_circledast_mul_transpose, rowBlockSeq_mul_circledast_mul_transpose,
    rowBlockSeq_mul_circledast_mul_transpose, sum_fin_two_mul_succ]
  simp_rw [sum_fin_two_mul_succ, rowBlockSlice_tegaBasis_cast, rowBlockSlice_tegaBasis_tail]
  have h00 : (∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
      extBlockMatrix B₀₀ B₀₁ B₁₀ B₁₁ ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ •
        (rowBlockSlice (tegaBasis A B m) r * (rowBlockSlice (tegaBasis A B m) s)ᵀ)) =
      ∑ r : Fin (2 * m), ∑ s : Fin (2 * m), B₀₀ r s •
        (rowBlockSlice (tegaBasis A B m) r * (rowBlockSlice (tegaBasis A B m) s)ᵀ) :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      simp [r.isLt, s.isLt]
  have h01 : (∑ r : Fin (2 * m), ∑ a : Fin 2,
      extBlockMatrix B₀₀ B₀₁ B₁₀ B₁₁ ⟨r.1, by omega⟩ ⟨2 * m + a.1, by omega⟩ •
        (rowBlockSlice (tegaBasis A B m) r * (rowBlockSlice (tegaPair A B m) a)ᵀ)) =
      ∑ r : Fin (2 * m), ∑ a : Fin 2, B₀₁ r a •
        (rowBlockSlice (tegaBasis A B m) r * (rowBlockSlice (tegaPair A B m) a)ᵀ) :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      simp [r.isLt, show ¬ (2 * m + a.1 < 2 * m) by omega]
  have h10 : (∑ a : Fin 2, ∑ s : Fin (2 * m),
      extBlockMatrix B₀₀ B₀₁ B₁₀ B₁₁ ⟨2 * m + a.1, by omega⟩ ⟨s.1, by omega⟩ •
        (rowBlockSlice (tegaPair A B m) a * (rowBlockSlice (tegaBasis A B m) s)ᵀ)) =
      ∑ a : Fin 2, ∑ s : Fin (2 * m), B₁₀ a s •
        (rowBlockSlice (tegaPair A B m) a * (rowBlockSlice (tegaBasis A B m) s)ᵀ) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      simp [s.isLt, show ¬ (2 * m + a.1 < 2 * m) by omega]
  have h11 : (∑ a : Fin 2, ∑ b : Fin 2,
      extBlockMatrix B₀₀ B₀₁ B₁₀ B₁₁ ⟨2 * m + a.1, by omega⟩ ⟨2 * m + b.1, by omega⟩ •
        (rowBlockSlice (tegaPair A B m) a * (rowBlockSlice (tegaPair A B m) b)ᵀ)) =
      ∑ a : Fin 2, ∑ b : Fin 2, B₁₁ a b •
        (rowBlockSlice (tegaPair A B m) a * (rowBlockSlice (tegaPair A B m) b)ᵀ) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp [show ¬ (2 * m + a.1 < 2 * m) by omega,
        show ¬ (2 * m + b.1 < 2 * m) by omega]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h00, h01, h10, h11]
  abel

/-- Exact residual representation (valid for all input dimensions `K₁, K₂`):
when `Y` solves `Y - T_m Y T_mᵀ = B_m B_mᵀ`,
`ℛ_m = 𝒱̃_{2(m+1)} * (M ⊛ ℐ_K) * 𝒱̃_{2(m+1)}ᵀ` where `M = [[0, M₀₁], [M₁₀, M₁₁]]` with
`M₀₁ = -T_m Y E_m T_{m+1,m}ᵀ`, `M₁₀ = -T_{m+1,m} E_mᵀ Y T_mᵀ`, and
`M₁₁ = -T_{m+1,m} E_mᵀ Y E_m T_{m+1,m}ᵀ`. -/
theorem extGlobalLyap_res_eq {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    {Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hY : Y - tegaT A B m * Y * (tegaT A B m)ᵀ =
      extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) :
    let M₀₁ := -(tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ)
    let M₁₀ := -(tegaTSubBlock A B m * (tegaE m)ᵀ * Y * (tegaT A B m)ᵀ)
    let M₁₁ := -(tegaTSubBlock A B m * (tegaE m)ᵀ * Y * tegaE m * (tegaTSubBlock A B m)ᵀ)
    extGlobalLyapRes A B m Y =
      tegaBasis A B (m + 1) *
        circledast (extBlockMatrix 0 M₀₁ M₁₀ M₁₁) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) *
        (tegaBasis A B (m + 1))ᵀ := by
  dsimp only
  let V := tegaBasis A B m
  let W := tegaPair A B m
  let I : Tensor4 K₁ K₂ K₁ K₂ ℝ := 1
  have hAV : A * V = V * circledast (tegaT A B m) I +
      W * circledast (tegaTSubBlock A B m * (tegaE m)ᵀ) I := (tega_decomp hA B hω hh).2 hm
  have h1 : Iᵀ = I := Matrix.transpose_one
  have hAVt : (A * V)ᵀ = circledast (tegaT A B m)ᵀ I * Vᵀ +
      circledast (tegaE m * (tegaTSubBlock A B m)ᵀ) I * Wᵀ := by
    rw [hAV, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      circledast_transpose, circledast_transpose, h1, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hmul4 : ∀ {a b c d : ℕ}
      (X : Tensor4 J₁ J₂ K₁ (a * K₂) ℝ) (P : Matrix (Fin a) (Fin b) ℝ)
      (Q : Matrix (Fin b) (Fin c) ℝ) (R : Matrix (Fin c) (Fin d) ℝ)
      (Z : Tensor4 J₁ J₂ K₁ (d * K₂) ℝ),
      (X * circledast P I) * circledast Q I * (circledast R I * Zᵀ) =
        X * circledast (P * Q * R) I * Zᵀ := fun X P Q R Z ↦ by
    simp only [circledast_mul_one, I, Matrix.mul_assoc]
  have hAXAt : A * extGlobalLyapApprox A B m Y * Aᵀ =
      V * circledast (tegaT A B m * Y * (tegaT A B m)ᵀ) I * Vᵀ +
      V * circledast (tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ) I * Wᵀ +
      W * circledast (tegaTSubBlock A B m * (tegaE m)ᵀ * Y * (tegaT A B m)ᵀ) I * Vᵀ +
      W * circledast (tegaTSubBlock A B m * (tegaE m)ᵀ * Y * tegaE m *
        (tegaTSubBlock A B m)ᵀ) I * Wᵀ := by
    have hassoc : A * extGlobalLyapApprox A B m Y * Aᵀ = (A * V) * circledast Y I * (A * V)ᵀ := by
      simp only [extGlobalLyapApprox, V, I, Matrix.mul_assoc, Matrix.transpose_mul]
    rw [hassoc, hAVt, hAV]; simp only [Matrix.add_mul, Matrix.mul_add]
    rw [hmul4 V (tegaT A B m) Y (tegaT A B m)ᵀ V,
      hmul4 V (tegaT A B m) Y (tegaE m * (tegaTSubBlock A B m)ᵀ) W,
      hmul4 W (tegaTSubBlock A B m * (tegaE m)ᵀ) Y (tegaT A B m)ᵀ V,
      hmul4 W (tegaTSubBlock A B m * (tegaE m)ᵀ) Y (tegaE m * (tegaTSubBlock A B m)ᵀ) W]
    simp only [Matrix.mul_assoc]; abel
  have hBBt : B * Bᵀ =
      V * circledast (extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) I * Vᵀ := by
    rw [← rowBlockSeq_single_mul_transpose B,
      (extGlobalLyapRHS_eq A B hm hω (fun r hr ↦ hh r (by omega))).2,
      Matrix.transpose_mul, circledast_transpose, h1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (circledast (extGlobalLyapRHS A B m) I), ← circledast_mul_one,
      ← Matrix.mul_assoc]
  have h00 : V * circledast (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) I * Vᵀ = 0 := by
    have hc0 : circledast (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) I = 0 := by
      simpa using circledast_smul_left (0 : ℝ) (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) I
    rw [hc0, Matrix.mul_zero, Matrix.zero_mul]
  have hneg : ∀ {a b : ℕ} (X : Tensor4 J₁ J₂ K₁ (a * K₂) ℝ)
      (M : Matrix (Fin a) (Fin b) ℝ) (Z : Tensor4 J₁ J₂ K₁ (b * K₂) ℝ),
      X * circledast (-M) I * Zᵀ = -(X * circledast M I * Zᵀ) := fun X M Z ↦ by
    have hcn : circledast (-M) I = -circledast M I := by
      simpa using circledast_smul_left (-1 : ℝ) M I
    rw [hcn, Matrix.mul_neg, Matrix.neg_mul]
  rw [extGlobalLyapRes, hAXAt, hBBt, tegaBasis_succ_mul_circledast_extBlockMatrix_mul_transpose]
  change extGlobalLyapApprox A B m Y - _ - _ = _
  rw [extGlobalLyapApprox_def, h00, zero_add, hneg, hneg, hneg]
  have hcancel : V * circledast Y I * Vᵀ -
      V * circledast (tegaT A B m * Y * (tegaT A B m)ᵀ) I * Vᵀ -
      V * circledast (extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) I * Vᵀ = 0 := by
    have hcn : ∀ M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
        circledast (-M) I = -circledast M I := fun M ↦ by
      simpa using circledast_smul_left (-1 : ℝ) M I
    have heq : V * circledast Y I * Vᵀ -
        V * circledast (tegaT A B m * Y * (tegaT A B m)ᵀ) I * Vᵀ -
        V * circledast (extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) I * Vᵀ =
        V * circledast (Y - tegaT A B m * Y * (tegaT A B m)ᵀ -
          extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) I * Vᵀ := by
      simp only [sub_eq_add_neg, circledast_add_left, hcn, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_neg, Matrix.neg_mul]
    rw [heq, hY, sub_self]; exact h00
  calc _ = (V * circledast Y I * Vᵀ -
          V * circledast (tegaT A B m * Y * (tegaT A B m)ᵀ) I * Vᵀ -
          V * circledast (extGlobalLyapRHS A B m * (extGlobalLyapRHS A B m)ᵀ) I * Vᵀ) +
        -(V * circledast (tegaT A B m * Y * tegaE m * (tegaTSubBlock A B m)ᵀ) I * Wᵀ) +
        -(W * circledast (tegaTSubBlock A B m * (tegaE m)ᵀ * Y * (tegaT A B m)ᵀ) I * Vᵀ) +
        -(W * circledast (tegaTSubBlock A B m * (tegaE m)ᵀ * Y * tegaE m *
          (tegaTSubBlock A B m)ᵀ) I * Wᵀ) := by abel
    _ = _ := by rw [hcancel, zero_add]

/-! ### 3. SVD Factored Form (Remark 3 / Eq. (57), Algorithm 3) -/

/-- Left SVD-truncated factor `𝒵_1 = 𝒱̃_{2m} * (P_r Σ_r^{1/2} ⊛ ℐ_K)` in Remark 3 and
Algorithm 3. -/
noncomputable def extGlobalLyapLeftFactor {J₁ J₂ K₁ K₂ r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (P_r : Matrix (Fin (2 * m)) (Fin r) ℝ) (S_half : Matrix (Fin r) (Fin r) ℝ) :
    Tensor4 J₁ J₂ K₁ (r * K₂) ℝ :=
  tegaBasis A B m * circledast (P_r * S_half) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)

theorem extGlobalLyapLeftFactor_def {J₁ J₂ K₁ K₂ r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (P_r : Matrix (Fin (2 * m)) (Fin r) ℝ) (S_half : Matrix (Fin r) (Fin r) ℝ) :
    extGlobalLyapLeftFactor A B m P_r S_half =
      tegaBasis A B m * circledast (P_r * S_half) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by rfl

/-- Right SVD-truncated factor `𝒵_2 = 𝒱̃_{2m} * (Q_r (Σ_r^{1/2})ᵀ ⊛ ℐ_K)` paired with
`extGlobalLyapLeftFactor` so that `𝒵_1 * 𝒵_2ᵀ = 𝒱̃_{2m} * ((P_r Σ_r Q_rᵀ) ⊛ ℐ_K) * 𝒱̃_{2m}ᵀ`
(line 867, Algorithm 3 line 878; repairing the premature transpose in line 869). -/
noncomputable def extGlobalLyapRightFactor {J₁ J₂ K₁ K₂ r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Q_r : Matrix (Fin (2 * m)) (Fin r) ℝ) (S_half : Matrix (Fin r) (Fin r) ℝ) :
    Tensor4 J₁ J₂ K₁ (r * K₂) ℝ :=
  tegaBasis A B m * circledast (Q_r * S_halfᵀ) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)

theorem extGlobalLyapRightFactor_def {J₁ J₂ K₁ K₂ r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Q_r : Matrix (Fin (2 * m)) (Fin r) ℝ) (S_half : Matrix (Fin r) (Fin r) ℝ) :
    extGlobalLyapRightFactor A B m Q_r S_half =
      tegaBasis A B m * circledast (Q_r * S_halfᵀ) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by rfl

/-- Product of truncated SVD factors equals the rank-`r` projected approximation:
`𝒵_1 * 𝒵_2ᵀ = extGlobalLyapApprox A B m (P_r * (S_half * S_half) * Q_rᵀ)`. -/
theorem extGlobalLyapLeftFactor_mul_transpose {J₁ J₂ K₁ K₂ r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (P_r Q_r : Matrix (Fin (2 * m)) (Fin r) ℝ) (S_half : Matrix (Fin r) (Fin r) ℝ) :
    extGlobalLyapLeftFactor A B m P_r S_half *
        (extGlobalLyapRightFactor A B m Q_r S_half)ᵀ =
      extGlobalLyapApprox A B m (P_r * (S_half * S_half) * Q_rᵀ) := by
  let I : Tensor4 K₁ K₂ K₁ K₂ ℝ := 1
  have h1 : Iᵀ = I := Matrix.transpose_one
  rw [extGlobalLyapLeftFactor_def, extGlobalLyapRightFactor_def, extGlobalLyapApprox_def,
    Matrix.transpose_mul, circledast_transpose, h1, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc
    (tegaBasis A B m * circledast (P_r * S_half) I) *
        (circledast (S_half * Q_rᵀ) I * (tegaBasis A B m)ᵀ)
        = tegaBasis A B m *
            (circledast (P_r * S_half) I * circledast (S_half * Q_rᵀ) I) *
            (tegaBasis A B m)ᵀ := by simp only [Matrix.mul_assoc]
    _ = tegaBasis A B m * circledast ((P_r * S_half) * (S_half * Q_rᵀ)) I *
            (tegaBasis A B m)ᵀ := by rw [← circledast_mul_one]
    _ = tegaBasis A B m * circledast (P_r * (S_half * S_half) * Q_rᵀ) I *
            (tegaBasis A B m)ᵀ := by simp only [Matrix.mul_assoc]

/-- **Constructive SVD factorization of `Y` and `dtol`-cutoff rank `r`** (Algorithm 3
lines 884–885): every `Y ∈ ℝ^{2m × 2m}` admits an SVD `Y = P * diag(σ) * Qᵀ`
with nonincreasing singular values `0 ≤ σ₀ ≥ σ₁ ≥ …` and cutoff rank `r ≤ 2m` selecting
`i < r ↔ dtol ≤ σ i`, yielding factored approximation
`𝒵_1 * 𝒵_2ᵀ = extGlobalLyapApprox A B m (P_r * Σ_r * Q_rᵀ)`. -/
theorem exists_extGlobalLyap_svd_factors {J₁ J₂ K₁ K₂ m : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (dtol : ℝ) :
    ∃ (P Q : Matrix.unitaryGroup (Fin (2 * m)) ℝ) (σ : Fin (2 * m) → ℝ)
      (r : ℕ) (hr : r ≤ 2 * m),
      (∀ i, 0 ≤ σ i) ∧
      Antitone σ ∧
      Y = (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) * Matrix.diagonal σ *
        (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ ∧
      (∀ i : Fin (2 * m), (i : ℕ) < r ↔ dtol ≤ σ i) ∧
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
      extGlobalLyapLeftFactor A B m P_r S_half *
          (extGlobalLyapRightFactor A B m Q_r S_half)ᵀ =
        extGlobalLyapApprox A B m (P_r * Sigma_r * Q_rᵀ) := by
  classical
  obtain ⟨P, V₀, hY⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Y
  let σ : Fin (2 * m) → ℝ := fun i ↦ (Matrix.toEuclideanLin Y).singularValues i
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ LinearMap.singularValues_nonneg _ i
  have hσ_anti : Antitone σ := fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij
  let s : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ dtol ≤ σ i
  let r : ℕ := s.card
  have hr : r ≤ 2 * m := by
    simpa [r] using (s.card_le_univ.trans_eq (Fintype.card_fin (2 * m)))
  have hcut : ∀ i : Fin (2 * m), (i : ℕ) < r ↔ dtol ≤ σ i := by
    intro i
    constructor
    · intro hi_lt
      by_contra hlt
      have hsub : s ⊆ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < i.1 := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hij
        have hj_ge : i ≤ j := Fin.le_def.mpr (not_lt.mp hij)
        exact hlt ((Finset.mem_filter.mp hj).2.trans (hσ_anti hj_ge))
      have hcard : r ≤ i.1 := (Finset.card_le_card hsub).trans_eq <| by
        rw [show (Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < i.1) =
            Finset.Iio i from by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          exact Fin.lt_def.symm]
        exact Fin.card_Iio i
      omega
    · intro hdt
      have hsub : Finset.univ.filter (fun j : Fin (2 * m) ↦ (j : ℕ) ≤ i.1) ⊆ s := by
        intro j hj
        have hji : j ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdt.trans (hσ_anti hji)⟩
      have hcard : i.1 + 1 ≤ r := by
        have hIic : (Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) ≤ i.1) =
            Finset.Iic i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          exact Fin.le_def.symm
        have hc := Finset.card_le_card hsub
        rwa [hIic, Fin.card_Iic] at hc
      omega
  have hVt : ((star V₀ : Matrix.unitaryGroup (Fin (2 * m)) ℝ) :
      Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ =
      (V₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  refine ⟨P, star V₀, σ, r, hr, hσ_nonneg, hσ_anti, by rwa [hVt], hcut, ?_⟩
  dsimp only
  rw [extGlobalLyapLeftFactor_mul_transpose]
  have hS : (Matrix.diagonal fun j : Fin r ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)) *
      (Matrix.diagonal fun j : Fin r ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)) =
      Matrix.diagonal fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ := by
    rw [Matrix.diagonal_mul_diagonal]
    ext j k
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with hjk
    · exact Real.mul_self_sqrt (hσ_nonneg _)
    · rfl
  rw [hS]

end Papers.arxiv_2305_09361
