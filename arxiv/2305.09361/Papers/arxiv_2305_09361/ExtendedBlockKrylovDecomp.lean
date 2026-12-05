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

public import Papers.arxiv_2305_09361.ExtendedBlockKrylov

/-!
# Extended Tensor Block Arnoldi Decomposition and `A`-Free Recursion

This module completes the formalization of the tensor extended block Arnoldi process (Section 5.2,
lines 918–961) of Hamadi, Jbilou, and Ratnani, *A model reduction method for large-scale linear
multidimensional dynamical systems* (`arXiv:2305.09361`), inside
`namespace Papers.arxiv_2305_09361` under standard Lean axioms:

1. **Column-Block Action of `𝒜` on Extended Block Basis Slices**:
   `etbaa_A_mul_even_slice`, `etbaa_A_mul_first_odd_slice`, `etbaa_A_mul_odd_slice_succ`, and
   the right-block-span bound `etbaa_A_mul_slice_in_span` showing that for every `c : Fin (2 * m)`,
   `𝒜 * rowBlockSlice (etbaaBasis A B m) c` is a right-Einstein linear combination of the first
   `2 * (c / 2 + 2)` slices of `etbaaBasis A B (m + 1)`.
2. **Block Upper-Hessenberg Structure and Extended Block Arnoldi Decomposition**:
   `blockTensorEntry_etbaaTBar`, `blockTensorEntry_etbaaT_eq_etbaaTBar`,
   `blockTensorEntry_etbaaTSubBlock_eq_etbaaTBar`, `etbaaTBar_block_gt_eq_zero`,
   `etbaaT_block_gt_eq_zero`, `etbaaBasis_succ_mul_blockTensorMatrix`, and `etbaa_decomp`.
3. **`𝒜`-Free Column-Block Recursion for `𝒯̄_m` and Subdiagonal Structure** (Section 5.2 Remark):
   Simoncini-type block recurrences `etbaaTBar_even_col_block`, `etbaaTBar_first_odd_col_block`,
   and `etbaaTBar_odd_col_block_succ` expressing `𝒯̄_m` purely from `ℋ̄_m` and `ℛ_0`, together
   with `etbaaTSubBlock_one_row_eq_zero` showing the bottom block row of `𝒯_{m+1,m}` vanishes.
4. **Step 7 Missing-Transpose Counterexample and Coupled Multi-Input Witness**:
   `etbaa_step7_missing_transpose_counterexample` disproving the literal `ℋ_{i,j} = 𝒱_i * 𝒲`
   projection in Algorithm 4 Step 7, and `etbaa_witness` exhibiting a concrete non-diagonal
   invertible multi-input (`K₁ * K₂ = 2 > 1`, `m = 2`) instance satisfying all ETBAA hypotheses
   and decompositions simultaneously.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 5.2 (lines 918–961):
* Algorithm 4: `etbaa_A_mul_even_slice`, `etbaa_A_mul_first_odd_slice`,
  `etbaa_A_mul_odd_slice_succ`, `etbaa_A_mul_slice_in_span`,
  `etbaa_step7_missing_transpose_counterexample`.
* Equations (`decomblock_ext`, lines 942–958): `etbaaTBar_block_gt_eq_zero`,
  `etbaaT_block_gt_eq_zero`, `etbaa_decomp`, `etbaaTSubBlock_one_row_eq_zero`.
* Remark (lines 959–961): `etbaaTBar_even_col_block`, `etbaaTBar_first_odd_col_block`,
  `etbaaTBar_odd_col_block_succ`.

## Formalization Notes

* Algorithm 4, Step 7 (`arXiv:2305.09361`, line 931) writes `ℋ_{i,j} = 𝒱_i * 𝒲` instead of
  `ℋ_{i,j} = 𝒱_iᵀ * 𝒲`; `etbaa_step7_missing_transpose_counterexample` exhibits an orthonormal
  `𝒱_i` where `𝒱_iᵀ * (𝒲 - 𝒱_i * (𝒱_i * 𝒲)) ≠ 0` while `𝒱_iᵀ * (𝒲 - 𝒱_i * (𝒱_iᵀ * 𝒲)) = 0`.
* Line 945 writes `𝒱_{2(m+1)}` for the `(m+1)`-st 2-block pair `𝒱_{m+1}` (`etbaaPair A B m`),
  and line 958 writes `|𝒪 ⋯ ℋ_{m+1,m}|` for the last block row `|𝒪 ⋯ 𝒯_{m+1,m}|` of `𝒯̄_m`.
-/

public section

namespace Papers.arxiv_2305_09361

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Column-Block Formulas for `𝒜 * rowBlockSlice (etbaaBasis A B m) c` -/

private lemma rowBlockSlice_mul_block {m n J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (W : Tensor4 J₁ J₂ K₁ (m * K₂) ℝ) (M : Tensor4 K₁ (m * K₂) I₁ (n * I₂) ℝ) (c : Fin n) :
    rowBlockSlice (W * M) c =
      ∑ i : Fin m, rowBlockSlice W i * blockTensorEntry M i c := by
  conv_lhs =>
    rw [← rowBlockSeq_rowBlockSlice W, ← blockTensorMatrix_blockTensorEntry M,
      rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq]

/-- Even-column slice expansion (`c = 2 * r`, `r < m`): `𝒜 * 𝒱_{r+1}^1` equals the right-Einstein
linear combination of the first `2 * (r + 2)` basis slices weighted by column `2 * r` of `ℋ̄_m`. -/
theorem etbaa_A_mul_even_slice {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m r : ℕ} (hr : r < m)
    (hHr : IsUnit (etbaaHSubBlock A B r)) :
    A * rowBlockSlice (etbaaPair A B r) 0 =
      ∑ s : Fin (2 * (r + 2)),
        rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩ *
          blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ := by
  have hw := etbaaWork_slice_eq_sum_etbaaHBar A B hr hHr 0
  rw [etbaaWork_def, rowBlockSlice_rowBlock2_zero] at hw
  simpa using hw

/-- First odd-column slice formula (`c = 1`): `𝒜 * 𝒱_1^2` is expressed in terms of `𝒱_1^1`,
`𝒜 * 𝒱_1^1`, and the `2 × 2` blocks of the initial QR factor `ℛ_0`. -/
theorem etbaa_A_mul_first_odd_slice {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (hR0 : IsUnit (etbaaR0 A B)) :
    A * rowBlockSlice (etbaaPair A B 0) 1 =
      (rowBlockSlice (etbaaPair A B 0) 0 * blockTensorEntry (etbaaR0 A B) 0 0 -
        (A * rowBlockSlice (etbaaPair A B 0) 0) * blockTensorEntry (etbaaR0 A B) 0 1) *
        (blockTensorEntry (etbaaR0 A B) 1 1)⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hqr : rowBlock2 B (A⁻¹ * B) = etbaaPair A B 0 * etbaaR0 A B := by
    rw [etbaaPair_zero_eq, etbaaR0_def]
    exact (tensorQR_orth_and_mul (by rwa [← etbaaR0_def])).2
  have hs1 := congrArg (fun W ↦ rowBlockSlice W 1) hqr
  rw [rowBlockSlice_rowBlock2_one, rowBlockSlice_mul_block, Fin.sum_univ_two] at hs1
  have hmulA := congrArg (fun X : Tensor4 J₁ J₂ K₁ K₂ ℝ ↦ A * X) hs1
  rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at hmulA
  conv at hmulA =>
    lhs
    rw [etbaa_B_eq_slice_zero_mul A B hR0]
  have hsub : (A * rowBlockSlice (etbaaPair A B 0) 1) * blockTensorEntry (etbaaR0 A B) 1 1 =
      rowBlockSlice (etbaaPair A B 0) 0 * blockTensorEntry (etbaaR0 A B) 0 0 -
        (A * rowBlockSlice (etbaaPair A B 0) 0) * blockTensorEntry (etbaaR0 A B) 0 1 :=
    eq_sub_iff_add_eq'.mpr hmulA.symm
  have hR0_up : IsUpperTriangularTensor (etbaaR0 A B) := by
    rw [etbaaR0_def]
    exact tensorQRR_isUpperTriangular _
  have hR11 : IsUnit (blockTensorEntry (etbaaR0 A B) 1 1) :=
    (isUnit_two_block_upperTriangular hR0_up hR0).2
  have hR11_det : IsUnit (blockTensorEntry (etbaaR0 A B) 1 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR11
  have hinv := congrArg
    (fun X : Tensor4 J₁ J₂ K₁ K₂ ℝ ↦ X * (blockTensorEntry (etbaaR0 A B) 1 1)⁻¹) hsub
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR11_det] using hinv

/-- Remaining odd-column slice formula (`c = 2 * k + 3`, `k + 1 < m`): `𝒜 * 𝒱_{k+2}^2` is
expressed in terms of `𝒱_{k+1}^2`, the preceding images `𝒜 * 𝒱_1^1, …, 𝒜 * 𝒱_{k+2}^1`, and
`ℋ̄_m`. -/
theorem etbaa_A_mul_odd_slice_succ {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m k : ℕ}
    (hk : k + 1 < m) (hHk : IsUnit (etbaaHSubBlock A B k)) :
    A * rowBlockSlice (etbaaPair A B (k + 1)) 1 =
      (rowBlockSlice (etbaaPair A B k) 1 -
        ∑ s : Fin (2 * k + 3),
          (A * rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩) *
            blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩) *
        (blockTensorEntry (etbaaHSubBlock A B k) 1 1)⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hw := etbaaWork_slice_eq_sum_etbaaHBar A B (by omega : k < m) hHk 1
  rw [etbaaWork_def, rowBlockSlice_rowBlock2_one] at hw
  have hmulA := congrArg (fun X : Tensor4 J₁ J₂ K₁ K₂ ℝ ↦ A * X) hw
  rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul, Matrix.mul_sum] at hmulA
  simp_rw [← Matrix.mul_assoc] at hmulA
  have hreidx :
      (∑ s : Fin (2 * (k + 2)),
          (A * rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩) *
            blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩
              ⟨2 * k + (1 : Fin 2).1, by omega⟩) =
        (∑ s : Fin (2 * k + 3),
          (A * rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩) *
            blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩) +
        (A * rowBlockSlice (etbaaPair A B (k + 1)) 1) *
          blockTensorEntry (etbaaHSubBlock A B k) 1 1 := by
    let e : Fin (2 * k + 3 + 1) ≃ Fin (2 * (k + 2)) := finCongr (by omega)
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    congr 1
    have hlast : (e (Fin.last (2 * k + 3))).1 = 2 * k + 3 := by simp [e]
    have hdiv1 : (2 * k + 3) / 2 = k + 1 := by omega
    have hmod1 : (⟨(2 * k + 3) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
      Fin.ext (by dsimp; omega)
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    have hmod2 : (⟨(2 * k + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
      Fin.ext (by dsimp; omega)
    have hnotle : ¬ (k + 1 ≤ k) := by omega
    congr 1
    · congr 1
      rw [hlast, hdiv1, hmod1]
    · rw [blockTensorEntry_etbaaHBar]
      simp only [hlast, Fin.val_one, hdiv1, hdiv2, hnotle, ↓reduceDIte, ↓reduceIte, hmod1, hmod2]
  rw [hreidx] at hmulA
  have hsub :
      (A * rowBlockSlice (etbaaPair A B (k + 1)) 1) *
        blockTensorEntry (etbaaHSubBlock A B k) 1 1 =
      rowBlockSlice (etbaaPair A B k) 1 -
        ∑ s : Fin (2 * k + 3),
          (A * rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩) *
            blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩ :=
    eq_sub_iff_add_eq'.mpr hmulA.symm
  have hHk_up : IsUpperTriangularTensor (etbaaHSubBlock A B k) := by
    rw [etbaaHSubBlock_def]
    exact tensorQRR_isUpperTriangular _
  have hH11 : IsUnit (blockTensorEntry (etbaaHSubBlock A B k) 1 1) :=
    (isUnit_two_block_upperTriangular hHk_up hHk).2
  have hH11_det : IsUnit (blockTensorEntry (etbaaHSubBlock A B k) 1 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH11
  have hinv := congrArg
    (fun X : Tensor4 J₁ J₂ K₁ K₂ ℝ ↦ X * (blockTensorEntry (etbaaHSubBlock A B k) 1 1)⁻¹) hsub
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH11_det] using hinv

private def sliceRightSpan {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (N : ℕ) :
    Submodule ℝ (Tensor4 J₁ J₂ K₁ K₂ ℝ) where
  carrier := {X | ∃ C : Fin N → Tensor4 K₁ K₂ K₁ K₂ ℝ,
    X = ∑ s : Fin N,
      rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩ * C s}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩
    refine ⟨C₁ + C₂, ?_⟩
    simp [Matrix.mul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro r _ ⟨C, rfl⟩
    refine ⟨r • C, ?_⟩
    simp [Matrix.mul_smul, Finset.smul_sum]

private lemma mul_mem_sliceRightSpan {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} {B : Tensor4 J₁ J₂ K₁ K₂ ℝ} {N : ℕ}
    {X : Tensor4 J₁ J₂ K₁ K₂ ℝ} (hX : X ∈ sliceRightSpan A B N)
    (D : Tensor4 K₁ K₂ K₁ K₂ ℝ) :
    X * D ∈ sliceRightSpan A B N := by
  rcases hX with ⟨C, rfl⟩
  refine ⟨fun s ↦ C s * D, ?_⟩
  rw [Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_assoc _ _ _

private lemma sliceRightSpan_mono {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) :
    sliceRightSpan A B N₁ ≤ sliceRightSpan A B N₂ := by
  rintro _ ⟨C, rfl⟩
  refine ⟨fun s ↦ if hs : s.1 < N₁ then C ⟨s.1, hs⟩ else 0, ?_⟩
  let e : Fin N₁ ⊕ Fin (N₂ - N₁) ≃ Fin N₂ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hright : (∑ y : Fin (N₂ - N₁),
      rowBlockSlice (etbaaPair A B ((e (Sum.inr y)).1 / 2))
        ⟨(e (Sum.inr y)).1 % 2, Nat.mod_lt _ two_pos⟩ *
        (if hs : (e (Sum.inr y)).1 < N₁ then C ⟨(e (Sum.inr y)).1, hs⟩ else 0)) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hge : ¬ ((e (Sum.inr y)).1 < N₁) := by
      simp [e, finSumFinEquiv]
    simp [hge]
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hval : (e (Sum.inl s)).1 = s.1 := by simp [e, finSumFinEquiv]
  simp [hval, s.isLt]

private lemma slice_mem_sliceRightSpan {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {s N : ℕ} (hs : s < N) :
    rowBlockSlice (etbaaPair A B (s / 2)) ⟨s % 2, Nat.mod_lt _ two_pos⟩ ∈
      sliceRightSpan A B N := by
  refine ⟨fun t ↦ if t.1 = s then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single ⟨s, hs⟩]
  · simp
  · intro t _ htne
    have hne : t.1 ≠ s := fun h ↦ htne (Fin.ext h)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- For every column block `c : Fin (2 * m)`, `𝒜 * rowBlockSlice (etbaaBasis A B m) c` is a
right-Einstein linear combination of the first `2 * (c / 2 + 2)` slices of
`etbaaBasis A B (m + 1)`. -/
theorem etbaa_A_mul_slice_in_span {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    (c : Fin (2 * m)) :
    ∃ C : Fin (2 * (c.1 / 2 + 2)) → Tensor4 K₁ K₂ K₁ K₂ ℝ,
      A * rowBlockSlice (etbaaBasis A B m) c =
        ∑ s : Fin (2 * (c.1 / 2 + 2)),
          rowBlockSlice (etbaaBasis A B (m + 1)) ⟨s.1, by omega⟩ * C s := by
  have hstrong : ∀ n : ℕ, n < 2 * m →
      A * rowBlockSlice (etbaaPair A B (n / 2)) ⟨n % 2, Nat.mod_lt _ two_pos⟩ ∈
        sliceRightSpan A B (2 * (n / 2 + 2)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr : r < m := by omega
        have hdiv : (r + r) / 2 = r := by omega
        have hmod : (⟨(r + r) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
          Fin.ext (by dsimp; omega)
        rw [hdiv, hmod, etbaa_A_mul_even_slice A B hr (hh r hr)]
        refine Submodule.sum_mem _ fun s _ ↦
          mul_mem_sliceRightSpan (slice_mem_sliceRightSpan A B s.isLt) _
      · rcases r with _ | k
        · have hm0 : 0 < m := by omega
          change A * rowBlockSlice (etbaaPair A B 0) 1 ∈ sliceRightSpan A B 4
          rw [etbaa_A_mul_first_odd_slice hA B hR0]
          refine mul_mem_sliceRightSpan (Submodule.sub_mem _ ?_ ?_) _
          · exact mul_mem_sliceRightSpan (slice_mem_sliceRightSpan A B (s := 0) (by omega)) _
          · exact mul_mem_sliceRightSpan (ih 0 (by omega) (by omega)) _
        · have hk : k + 1 < m := by omega
          have hdiv : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
          have hmod : (⟨(2 * (k + 1) + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
            Fin.ext (by dsimp; omega)
          rw [hdiv, hmod, etbaa_A_mul_odd_slice_succ (m := m) hA B hk (hh k (by omega))]
          refine mul_mem_sliceRightSpan (Submodule.sub_mem _ ?_ ?_) _
          · have hk_eq : rowBlockSlice (etbaaPair A B k) 1 =
                rowBlockSlice (etbaaPair A B ((2 * k + 1) / 2))
                  ⟨(2 * k + 1) % 2, Nat.mod_lt _ two_pos⟩ := by
              have hd : (2 * k + 1) / 2 = k := by omega
              have hm1 : (⟨(2 * k + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
                Fin.ext (by dsimp; omega)
              rw [hd, hm1]
            rw [hk_eq]
            exact slice_mem_sliceRightSpan A B (s := 2 * k + 1) (N := 2 * (k + 1 + 2)) (by omega)
          · refine Submodule.sum_mem _ fun s _ ↦ mul_mem_sliceRightSpan ?_ _
            exact sliceRightSpan_mono A B (by omega) (ih s.1 (by omega) (by omega))
  rcases hstrong c.1 c.isLt with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rw [rowBlockSlice_etbaaBasis, hC]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [rowBlockSlice_etbaaBasis]

/-! ### 2. Block Upper-Hessenberg Structure and Extended Block Arnoldi Decomposition -/

private lemma rowBlockSlice_etbaaBasis_succ_orth {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    (i j : Fin (2 * (m + 1))) :
    (rowBlockSlice (etbaaBasis A B (m + 1)) i)ᵀ *
      rowBlockSlice (etbaaBasis A B (m + 1)) j = if i = j then 1 else 0 := by
  have horth := congrArg (fun M ↦ blockTensorEntry M i j)
    (etbaaBasis_succ_transpose_mul_self A B hR0 hh)
  rw [blockTensorEntry_transpose_mul, ← blockTensorMatrix_one (2 * (m + 1)) K₁ K₂,
    blockTensorEntry_blockTensorMatrix] at horth
  exact horth

/-- Block entry `(i, c)` of `etbaaTBar A B m` equals `(𝒱̃_{2(m+1), i})ᵀ * (𝒜 * 𝒱̃_{2m, c})`. -/
theorem blockTensorEntry_etbaaTBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (i : Fin (2 * (m + 1))) (c : Fin (2 * m)) :
    blockTensorEntry (etbaaTBar A B m) i c =
      (rowBlockSlice (etbaaBasis A B (m + 1)) i)ᵀ *
        (A * rowBlockSlice (etbaaBasis A B m) c) := by
  rw [etbaaTBar_def, blockTensorEntry_transpose_mul, rowBlockSlice_mul_left]

/-- `etbaaT A B m` agrees blockwise with the leading `2m × 2m` block subtensor of
`etbaaTBar A B m`. -/
theorem blockTensorEntry_etbaaT_eq_etbaaTBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (i c : Fin (2 * m)) :
    blockTensorEntry (etbaaT A B m) i c =
      blockTensorEntry (etbaaTBar A B m) ⟨i.1, by omega⟩ c := by
  simp only [etbaaT_def, blockTensorEntry_transpose_mul, rowBlockSlice_mul_left,
    blockTensorEntry_etbaaTBar, rowBlockSlice_etbaaBasis]

/-- For `0 < m`, `etbaaTSubBlock A B m` agrees with the bottom-right `2 × 2` block of
`etbaaTBar A B m`. -/
theorem blockTensorEntry_etbaaTSubBlock_eq_etbaaTBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ} (hm : 0 < m)
    (a b : Fin 2) :
    blockTensorEntry (etbaaTSubBlock A B m) a b =
      blockTensorEntry (etbaaTBar A B m) ⟨2 * m + a.1, by omega⟩
        ⟨2 * (m - 1) + b.1, by omega⟩ := by
  rw [etbaaTSubBlock_def, blockTensorEntry_transpose_mul, rowBlockSlice_mul_left,
    blockTensorEntry_etbaaTBar, rowBlockSlice_etbaaBasis, rowBlockSlice_etbaaBasis]
  have hdiv1 : (2 * m + a.1) / 2 = m := by omega
  have hmod1 : (⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a :=
    Fin.ext (by dsimp; omega)
  have hdiv2 : (2 * (m - 1) + b.1) / 2 = m - 1 := by omega
  have hmod2 : (⟨(2 * (m - 1) + b.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b :=
    Fin.ext (by dsimp; omega)
  dsimp only
  rw [hdiv1, hmod1, hdiv2, hmod2]

/-- **Block upper-Hessenberg structure of `𝒯̄_m`**: all `2 × 2` blocks strictly below the first
block subdiagonal (`c / 2 + 1 < i / 2`) vanish identically. -/
theorem etbaaTBar_block_gt_eq_zero {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {i : Fin (2 * (m + 1))} {c : Fin (2 * m)} (hgt : c.1 / 2 + 1 < i.1 / 2) :
    blockTensorEntry (etbaaTBar A B m) i c = 0 := by
  obtain ⟨C, hC⟩ := etbaa_A_mul_slice_in_span hA B hR0 hh c
  rw [blockTensorEntry_etbaaTBar, hC, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← Matrix.mul_assoc, rowBlockSlice_etbaaBasis_succ_orth A B hR0 hh]
  have hs : s.1 < 2 * (c.1 / 2 + 2) := s.isLt
  have hne : i ≠ ⟨s.1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [hne]

/-- **Block upper-Hessenberg structure of `𝒯_m`**: all `2 × 2` blocks strictly below the first
block subdiagonal (`c / 2 + 1 < i / 2`) vanish identically. -/
theorem etbaaT_block_gt_eq_zero {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {i c : Fin (2 * m)} (hgt : c.1 / 2 + 1 < i.1 / 2) :
    blockTensorEntry (etbaaT A B m) i c = 0 := by
  rw [blockTensorEntry_etbaaT_eq_etbaaTBar]
  exact etbaaTBar_block_gt_eq_zero hA B hR0 hh hgt

/-- Splitting `etbaaBasis A B (m + 1) * M` into its leading `2m`-block part on `etbaaBasis A B m`
and its trailing `2`-block part on `etbaaPair A B m`. -/
theorem etbaaBasis_succ_mul_blockTensorMatrix {n J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (G : Fin (2 * (m + 1)) → Fin n → Tensor4 K₁ K₂ I₁ I₂ ℝ) :
    etbaaBasis A B (m + 1) * blockTensorMatrix G =
      etbaaBasis A B m * blockTensorMatrix (fun (i : Fin (2 * m)) c ↦ G ⟨i.1, by omega⟩ c) +
        etbaaPair A B m *
          blockTensorMatrix (fun (a : Fin 2) c ↦ G ⟨2 * m + a.1, by omega⟩ c) := by
  rw [← rowBlockSeq_rowBlockSlice (etbaaBasis A B (m + 1) * blockTensorMatrix G),
    ← rowBlockSeq_rowBlockSlice
      (etbaaBasis A B m * blockTensorMatrix (fun (i : Fin (2 * m)) c ↦ G ⟨i.1, by omega⟩ c) +
        etbaaPair A B m *
          blockTensorMatrix (fun (a : Fin 2) c ↦ G ⟨2 * m + a.1, by omega⟩ c))]
  congr 1
  funext c
  rw [rowBlockSlice_mul_block, rowBlockSlice_add, rowBlockSlice_mul_block, rowBlockSlice_mul_block]
  let e : Fin (2 * m) ⊕ Fin 2 ≃ Fin (2 * (m + 1)) :=
    finSumFinEquiv.trans (finCongr (by ring))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hval : (e (Sum.inl i)).1 = i.1 := by simp [e, finSumFinEquiv]
    have hfin : e (Sum.inl i) = ⟨i.1, by omega⟩ := Fin.ext hval
    rw [hfin, blockTensorEntry_blockTensorMatrix, blockTensorEntry_blockTensorMatrix,
      rowBlockSlice_etbaaBasis, rowBlockSlice_etbaaBasis]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hval : (e (Sum.inr a)).1 = 2 * m + a.1 := by simp [e, finSumFinEquiv]
    have hfin : e (Sum.inr a) = ⟨2 * m + a.1, by omega⟩ := Fin.ext hval
    have hdiv : (2 * m + a.1) / 2 = m := by omega
    have hmod : (⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a :=
      Fin.ext (by dsimp; omega)
    rw [hfin, blockTensorEntry_blockTensorMatrix, blockTensorEntry_blockTensorMatrix,
      rowBlockSlice_etbaaBasis]
    dsimp only
    rw [hdiv, hmod]

/-- **Extended Block Arnoldi Decompositions**: under invertibility of `𝒜` and non-breakdown of
the thin tensor QR steps, `𝒜 * 𝒱̃_{2m} = 𝒱̃_{2(m+1)} * 𝒯̄_m` and
`𝒜 * 𝒱̃_{2m} = 𝒱̃_{2m} * 𝒯_m + 𝒱_{m+1} * (𝒯_{m+1,m} * ℰ_{2m}ᵀ)`. -/
theorem etbaa_decomp {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : IsUnit (etbaaR0 A B)) (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r)) :
    A * etbaaBasis A B m = etbaaBasis A B (m + 1) * etbaaTBar A B m ∧
    A * etbaaBasis A B m =
      etbaaBasis A B m * etbaaT A B m +
        etbaaPair A B m * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ) := by
  have hpart1 : A * etbaaBasis A B m = etbaaBasis A B (m + 1) * etbaaTBar A B m := by
    rw [← rowBlockSeq_rowBlockSlice (A * etbaaBasis A B m),
      ← rowBlockSeq_rowBlockSlice (etbaaBasis A B (m + 1) * etbaaTBar A B m)]
    congr 1; funext c
    rw [rowBlockSlice_mul_left, rowBlockSlice_mul_block]
    obtain ⟨C, hC⟩ := etbaa_A_mul_slice_in_span hA B hR0 hh c
    have hTBar_entry : ∀ i : Fin (2 * (m + 1)),
        blockTensorEntry (etbaaTBar A B m) i c =
          if hi : i.1 < 2 * (c.1 / 2 + 2) then C ⟨i.1, hi⟩ else 0 := by
      intro i
      rw [blockTensorEntry_etbaaTBar, hC, Matrix.mul_sum]
      by_cases hi : i.1 < 2 * (c.1 / 2 + 2)
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · rw [← Matrix.mul_assoc, rowBlockSlice_etbaaBasis_succ_orth A B hR0 hh]
          have hfeq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
          simp [← hfeq, hi]
        · intro s _ hsne
          rw [← Matrix.mul_assoc, rowBlockSlice_etbaaBasis_succ_orth A B hR0 hh]
          have hne : i ≠ ⟨s.1, by omega⟩ := fun h ↦ hsne (Fin.ext (congrArg Fin.val h).symm)
          simp [hne]
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [← Matrix.mul_assoc, rowBlockSlice_etbaaBasis_succ_orth A B hR0 hh]
        have hs : s.1 < 2 * (c.1 / 2 + 2) := s.isLt
        have hne : i ≠ ⟨s.1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hne]
    rw [hC]; simp_rw [hTBar_entry]
    let e : Fin (2 * (c.1 / 2 + 2)) ⊕ Fin (2 * (m + 1) - 2 * (c.1 / 2 + 2)) ≃
        Fin (2 * (m + 1)) := finSumFinEquiv.trans (finCongr (by omega))
    symm
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have htail :
        (∑ y : Fin (2 * (m + 1) - 2 * (c.1 / 2 + 2)),
          rowBlockSlice (etbaaBasis A B (m + 1)) (e (Sum.inr y)) *
            (if hi : (e (Sum.inr y)).1 < 2 * (c.1 / 2 + 2) then
              C ⟨(e (Sum.inr y)).1, hi⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hge : ¬ ((e (Sum.inr y)).1 < 2 * (c.1 / 2 + 2)) := by simp [e, finSumFinEquiv]
      simp [hge]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfin : e (Sum.inl s) = ⟨s.1, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv])
    simp [hfin, s.isLt]
  refine ⟨hpart1, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext ⟨_, _⟩ ⟨_, kp⟩; exact (Fin.cast (by simp) kp).elim0
  · rw [hpart1, ← blockTensorMatrix_blockTensorEntry (etbaaTBar A B m),
      etbaaBasis_succ_mul_blockTensorMatrix]
    congr 1
    · congr 1
      rw [← blockTensorMatrix_blockTensorEntry (etbaaT A B m)]
      congr 1; funext i c
      exact (blockTensorEntry_etbaaT_eq_etbaaTBar A B m i c).symm
    · rw [← rowBlockSeq_rowBlockSlice
        (etbaaPair A B m *
          blockTensorMatrix (fun (a : Fin 2) c ↦
            blockTensorEntry (etbaaTBar A B m) ⟨2 * m + a.1, by omega⟩ c)),
        ← rowBlockSeq_rowBlockSlice
          (etbaaPair A B m * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ))]
      congr 1
      funext c
      rw [rowBlockSlice_etbaaPair_mul_subBlock_mul_etbaaE_transpose _ _ hm c,
        rowBlockSlice_mul_block]
      by_cases hcl : c.1 < 2 * (m - 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcl h]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [blockTensorEntry_blockTensorMatrix,
          etbaaTBar_block_gt_eq_zero hA B hR0 hh (by dsimp; omega), Matrix.mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcl, rowBlockSlice_mul_block]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [blockTensorEntry_blockTensorMatrix,
          blockTensorEntry_etbaaTSubBlock_eq_etbaaTBar A B hm]
        congr 2
        ext
        dsimp
        omega

/-! ### 3. `𝒜`-Free Column-Block Recursion for `𝒯̄_m` and Vanishing Subdiagonal Row -/

/-- **Even column-blocks of `𝒯̄_m`**: for `r < m`, column `2 * r` of `𝒯̄_m` coincides identically
with column `2 * r` of `ℋ̄_m`. -/
theorem etbaaTBar_even_col_block {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m r : ℕ} (hr : r < m)
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ q < m, IsUnit (etbaaHSubBlock A B q))
    (i : Fin (2 * (m + 1))) :
    blockTensorEntry (etbaaTBar A B m) i ⟨2 * r, by omega⟩ =
      blockTensorEntry (etbaaHBar A B m) i ⟨2 * r, by omega⟩ := by
  have hslice : rowBlockSlice (etbaaBasis A B m) ⟨2 * r, by omega⟩ =
      rowBlockSlice (etbaaPair A B r) 0 := by
    rw [rowBlockSlice_etbaaBasis]
    have hdiv : (2 * r) / 2 = r := by omega
    have hmod : (⟨(2 * r) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
    dsimp only
    rw [hdiv, hmod]
  rw [blockTensorEntry_etbaaTBar, hslice, etbaa_A_mul_even_slice A B hr (hh r hr), Matrix.mul_sum]
  have hterm : ∀ s : Fin (2 * (r + 2)),
      (rowBlockSlice (etbaaBasis A B (m + 1)) i)ᵀ *
        (rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩ *
          blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩) =
      if i.1 = s.1 then
        blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩
      else 0 := by
    intro s
    have hs_eq : rowBlockSlice (etbaaPair A B (s.1 / 2)) ⟨s.1 % 2, Nat.mod_lt _ two_pos⟩ =
        rowBlockSlice (etbaaBasis A B (m + 1)) ⟨s.1, by omega⟩ :=
      (rowBlockSlice_etbaaBasis A B (m + 1) ⟨s.1, by omega⟩).symm
    rw [hs_eq, ← Matrix.mul_assoc, rowBlockSlice_etbaaBasis_succ_orth A B hR0 hh]
    by_cases his : i.1 = s.1
    · have hfeq : i = ⟨s.1, by omega⟩ := Fin.ext his
      simp [← hfeq, his]
    · have hfne : i ≠ ⟨s.1, by omega⟩ := fun h ↦ his (congrArg Fin.val h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfne,
        ite_eq_right_iff.mpr fun h ↦ absurd h his, Matrix.zero_mul]
  simp_rw [hterm]
  by_cases hi : i.1 < 2 * (r + 2)
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp
    · intro s _ hsne
      have hne : i.1 ≠ s.1 := fun h ↦ hsne (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · have hzero : (∑ s : Fin (2 * (r + 2)),
        if i.1 = s.1 then
          blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : i.1 ≠ s.1 := by omega
      simp [hne]
    rw [hzero, blockTensorEntry_etbaaHBar]
    have hq : (2 * r) / 2 = r := by omega
    have hnotle : ¬ (i.1 / 2 ≤ r) := by omega
    have hne_succ : i.1 / 2 ≠ r + 1 := by omega
    simp [hq, hnotle, hne_succ]

/-- **First odd column-block of `𝒯̄_m`** (`c = 1`): computed directly from `ℛ_0` and column `0`
of `ℋ̄_m` without extra multiplications by `𝒜`. -/
theorem etbaaTBar_first_odd_col_block {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B)) (hh : ∀ q < m, IsUnit (etbaaHSubBlock A B q))
    (i : Fin (2 * (m + 1))) :
    blockTensorEntry (etbaaTBar A B m) i ⟨1, by omega⟩ =
      ((if i.1 = 0 then blockTensorEntry (etbaaR0 A B) 0 0 else 0) -
        blockTensorEntry (etbaaHBar A B m) i ⟨0, by omega⟩ *
          blockTensorEntry (etbaaR0 A B) 0 1) *
        (blockTensorEntry (etbaaR0 A B) 1 1)⁻¹ := by
  have hs1 : rowBlockSlice (etbaaBasis A B m) ⟨1, by omega⟩ =
      rowBlockSlice (etbaaPair A B 0) 1 := by simp [rowBlockSlice_etbaaBasis]
  have hs0_succ : rowBlockSlice (etbaaPair A B 0) 0 =
      rowBlockSlice (etbaaBasis A B (m + 1)) ⟨0, by omega⟩ := by simp [rowBlockSlice_etbaaBasis]
  have hs0_m : rowBlockSlice (etbaaPair A B 0) 0 =
      rowBlockSlice (etbaaBasis A B m) ⟨0, by omega⟩ := by simp [rowBlockSlice_etbaaBasis]
  rw [blockTensorEntry_etbaaTBar, hs1, etbaa_A_mul_first_odd_slice hA B hR0,
    ← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1; congr 1
  · rw [hs0_succ, rowBlockSlice_etbaaBasis_succ_orth A B hR0 hh]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hi0) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hi0 h, Matrix.one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hi0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi0, Matrix.zero_mul]
  · congr 1
    rw [hs0_m, ← blockTensorEntry_etbaaTBar A B m i ⟨0, by omega⟩]
    exact etbaaTBar_even_col_block A B hm hR0 hh i

/-- **Remaining odd column-blocks of `𝒯̄_m`** (`c = 2 * k + 3`, `k + 1 < m`): computed recursively
from earlier columns `< 2 * k + 3` of `𝒯̄_m` and column `2 * k + 1` of `ℋ̄_m` without extra
multiplications by `𝒜`. -/
theorem etbaaTBar_odd_col_block_succ {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m k : ℕ}
    (hk : k + 1 < m) (hR0 : IsUnit (etbaaR0 A B)) (hh : ∀ q < m, IsUnit (etbaaHSubBlock A B q))
    (i : Fin (2 * (m + 1))) :
    blockTensorEntry (etbaaTBar A B m) i ⟨2 * k + 3, by omega⟩ =
      ((if i.1 = 2 * k + 1 then 1 else 0) -
        ∑ s : Fin (2 * k + 3),
          blockTensorEntry (etbaaTBar A B m) i ⟨s.1, by omega⟩ *
            blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩) *
        (blockTensorEntry (etbaaHSubBlock A B k) 1 1)⁻¹ := by
  have hs_col : rowBlockSlice (etbaaBasis A B m) ⟨2 * k + 3, by omega⟩ =
      rowBlockSlice (etbaaPair A B (k + 1)) 1 := by
    rw [rowBlockSlice_etbaaBasis]; dsimp only
    rw [show (2 * k + 3) / 2 = k + 1 by omega,
      show (⟨(2 * k + 3) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
  have hs_k1 : rowBlockSlice (etbaaPair A B k) 1 =
      rowBlockSlice (etbaaBasis A B (m + 1)) ⟨2 * k + 1, by omega⟩ := by
    rw [rowBlockSlice_etbaaBasis]; dsimp only
    rw [show (2 * k + 1) / 2 = k by omega,
      show (⟨(2 * k + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
  rw [blockTensorEntry_etbaaTBar, hs_col, etbaa_A_mul_odd_slice_succ hA B hk (hh k (by omega)),
    ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_sum]
  congr 1; congr 1
  · rw [hs_k1, rowBlockSlice_etbaaBasis_succ_orth A B hR0 hh]
    by_cases hi : i.1 = 2 * k + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hi) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Matrix.mul_assoc]; congr 1
    simp only [blockTensorEntry_etbaaTBar, rowBlockSlice_etbaaBasis]

/-- **Vanishing bottom row of `𝒯_{m+1,m}`**: for `0 < m`, both `(1, 0)` and `(1, 1)` blocks of
`etbaaTSubBlock A B m` vanish identically (`𝒜 * 𝒱_m` is orthogonal to `𝒱_{m+1}^2`). -/
theorem etbaaTSubBlock_one_row_eq_zero {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r)) (b : Fin 2) :
    blockTensorEntry (etbaaTSubBlock A B m) 1 b = 0 := by
  have hH0 : blockTensorEntry (etbaaHBar A B m) ⟨2 * m + 1, by omega⟩
      ⟨2 * (m - 1), by omega⟩ = 0 := by
    rw [blockTensorEntry_etbaaHBar]
    dsimp only
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    have hdiv2 : (2 * (m - 1)) / 2 = m - 1 := by omega
    have hmod1 : (⟨(2 * m + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
      Fin.ext (by dsimp; omega)
    have hmod2 : (⟨(2 * (m - 1)) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
      Fin.ext (by dsimp; omega)
    rw [hdiv2, hmod1, hmod2, etbaaHSubBlock_def]
    exact blockTensorEntry_one_zero_eq_zero_of_isUpperTriangular (tensorQRR_isUpperTriangular _)
  have hb0 : blockTensorEntry (etbaaTBar A B m) ⟨2 * m + 1, by omega⟩
      ⟨2 * (m - 1), by omega⟩ = 0 :=
    (etbaaTBar_even_col_block A B (by omega : m - 1 < m) hR0 hh ⟨2 * m + 1, by omega⟩).trans hH0
  fin_cases b
  · dsimp only
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      blockTensorEntry_etbaaTSubBlock_eq_etbaaTBar A B hm 1 0]
    simpa using hb0
  · dsimp only
    rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
      blockTensorEntry_etbaaTSubBlock_eq_etbaaTBar A B hm 1 1]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
    · have h1 := etbaaTBar_first_odd_col_block hA B hm hR0 hh ⟨3, by omega⟩
      have hH0' : blockTensorEntry (etbaaHBar A B 1) ⟨3, by omega⟩ ⟨0, by omega⟩ = 0 := hH0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hH0', Matrix.zero_mul, sub_zero,
        Matrix.zero_mul] at h1
      exact h1
    · let k := m - 2
      have hk : k + 1 < m := by omega
      have hrow : (⟨2 * m + (1 : Fin 2).1, by omega⟩ : Fin (2 * (m + 1))) =
          ⟨2 * m + 1, by omega⟩ := rfl
      have hcol : (⟨2 * (m - 1) + (1 : Fin 2).1, by omega⟩ : Fin (2 * m)) =
          ⟨2 * k + 3, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hrow, hcol, etbaaTBar_odd_col_block_succ hA B hk hR0 hh ⟨2 * m + 1, by omega⟩]
      have hne : 2 * m + 1 ≠ 2 * k + 1 := by omega
      have hsum0 : (∑ s : Fin (2 * k + 3),
          blockTensorEntry (etbaaTBar A B m) ⟨2 * m + 1, by omega⟩ ⟨s.1, by omega⟩ *
            blockTensorEntry (etbaaHBar A B m) ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hs : s.1 < 2 * k + 2
        · rw [etbaaTBar_block_gt_eq_zero hA B hR0 hh (by dsimp; omega), Matrix.zero_mul]
        · have hs_eq : (⟨s.1, by omega⟩ : Fin (2 * m)) = ⟨2 * (m - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hs_eq, hb0, Matrix.zero_mul]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hsum0, sub_zero, Matrix.zero_mul]

/-! ### 4. Missing-Transpose Counterexample and Coupled Multi-Input Witness -/

/-- **Missing-transpose projection counterexample**: on `J₁ = K₁ = 1, J₂ = 2, K₂ = 1`, the
90-degree rotation 2-block tensor `𝒱` satisfies `𝒱ᵀ * 𝒱 = 1`, yet the untransposed projection
`ℋ_lit = 𝒱 * 𝒲`, `𝒲_lit = 𝒲 - 𝒱 * ℋ_lit` fails to orthogonalize (`𝒱ᵀ * 𝒲_lit ≠ 0`), whereas
the transposed formula `ℋ = 𝒱ᵀ * 𝒲`, `𝒲_orth = 𝒲 - 𝒱 * ℋ` yields `𝒱ᵀ * 𝒲_orth = 0`. -/
theorem etbaa_step7_missing_transpose_counterexample :
    ∃ V W : Tensor4 1 2 1 (2 * 1) ℝ,
      Vᵀ * V = 1 ∧ Vᵀ * (W - V * (V * W)) ≠ 0 ∧ Vᵀ * (W - V * (Vᵀ * W)) = 0 := by
  let V : Tensor4 1 2 1 (2 * 1) ℝ :=
    Matrix.of fun (_, j₂) (_, k₂) ↦
      if j₂ = 0 ∧ k₂ = 1 then -1 else if j₂ = 1 ∧ k₂ = 0 then 1 else 0
  let W : Tensor4 1 2 1 (2 * 1) ℝ := 1
  have hVV : Vᵀ * V = 1 := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩; fin_cases i₁; fin_cases k₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases i₂ <;> fin_cases k₂ <;> simp [V]
  refine ⟨V, W, hVV, ?_, ?_⟩
  · intro hzero
    have h01 := congr_fun (congr_fun hzero (0, 0)) (0, 1)
    have hcalc : (Vᵀ * (W - V * (V * W))) (0, 0) (0, 1) = 2 := by
      simp only [W, Matrix.mul_one]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_one, V, Matrix.of_apply]
      norm_num
    rw [hcalc] at h01; norm_num at h01
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, hVV, Matrix.one_mul, sub_self]

/-- **Coupled non-diagonal multi-input ETBAA witness** (`J₁ = 2, J₂ = 6, K₁ = 2, K₂ = 1, m = 2`):
`𝒜` permutes six `2 × 1` blocks (so `K₁ * K₂ = 2 > 1` and `¬ IsDiagonalTensor4 A`), and all QR
steps, basis orthonormality, and extended block Arnoldi decompositions hold jointly. -/
theorem etbaa_witness :
    ∃ (A : Tensor4 2 6 2 6 ℝ) (B : Tensor4 2 6 2 1 ℝ),
      IsUnit A ∧ ¬ IsDiagonalTensor4 A ∧ IsUnit (etbaaR0 A B) ∧
      (∀ r < 2, IsUnit (etbaaHSubBlock A B r)) ∧
      (etbaaBasis A B 3)ᵀ * etbaaBasis A B 3 = 1 ∧
      A * etbaaBasis A B 2 = etbaaBasis A B 3 * etbaaTBar A B 2 ∧
      A * etbaaBasis A B 2 =
        etbaaBasis A B 2 * etbaaT A B 2 +
          etbaaPair A B 2 * (etbaaTSubBlock A B 2 * (etbaaE 2 1 2)ᵀ) := by
  let σ : Fin 6 → Fin 6 := ![3, 0, 4, 2, 5, 1]
  let σ_inv : Fin 6 → Fin 6 := ![1, 5, 3, 0, 2, 4]
  have hσ_left : ∀ p : Fin 6, σ_inv (σ p) = p := fun p ↦ by fin_cases p <;> decide
  have hσ_right : ∀ p : Fin 6, σ (σ_inv p) = p := fun p ↦ by fin_cases p <;> decide
  have hσ_inj : Function.Injective σ := Function.HasLeftInverse.injective ⟨σ_inv, hσ_left⟩
  let A : Tensor4 2 6 2 6 ℝ :=
    Matrix.of fun (j₁, j₂) (i₁, i₂) ↦ if j₁ = i₁ ∧ σ j₂ = i₂ then 1 else 0
  let Ainv : Tensor4 2 6 2 6 ℝ :=
    Matrix.of fun (j₁, j₂) (i₁, i₂) ↦ if j₁ = i₁ ∧ j₂ = σ i₂ then 1 else 0
  have hAAinv : A * Ainv = 1 := by
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    simp only [Matrix.mul_apply, A, Ainv, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    rw [Finset.sum_eq_single (j₁, σ j₂)]
    · by_cases h1 : j₁ = i₁
      · subst h1
        by_cases h2 : j₂ = i₂
        · subst h2; simp
        · simp [h2, show σ j₂ ≠ σ i₂ from fun h ↦ h2 (hσ_inj h)]
      · simp [h1]
    · rintro ⟨m₁, m₂⟩ _ hm; simp [show ¬ (j₁ = m₁ ∧ σ j₂ = m₂) from fun ⟨rfl, rfl⟩ ↦ hm rfl]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hAinvA : Ainv * A = 1 := by
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    simp only [Matrix.mul_apply, A, Ainv, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    rw [Finset.sum_eq_single (j₁, σ_inv j₂)]
    · by_cases h : j₁ = i₁ ∧ j₂ = i₂ <;> simp [h, hσ_right]
    · rintro ⟨m₁, m₂⟩ _ hm
      simp [show ¬ (j₁ = m₁ ∧ j₂ = σ m₂) from fun ⟨rfl, h⟩ ↦ hm (Prod.ext rfl (by rw [h, hσ_left]))]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hA : IsUnit A := ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩
  have hAinv_eq : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hAAinv
  have hnot_diag : ¬ IsDiagonalTensor4 A := by
    rw [isDiagonalTensor4_iff]
    intro hd
    have h03 := hd (j := (0, 0)) (k := (0, 3)) (by decide)
    simp [A, σ] at h03
  let eBlock : Fin 6 → Tensor4 2 6 2 1 ℝ := fun p ↦
    Matrix.of fun (j₁, j₂) (k₁, _) ↦ if j₁ = k₁ ∧ j₂ = p then 1 else 0
  let B : Tensor4 2 6 2 1 ℝ := eBlock 2
  have hA_eBlock : ∀ p : Fin 6, A * eBlock p = eBlock (σ_inv p) := by
    intro p; ext ⟨j₁, j₂⟩ ⟨k₁, _⟩
    simp only [Matrix.mul_apply, A, eBlock, Matrix.of_apply]
    rw [Finset.sum_eq_single (j₁, σ j₂)]
    · simp only [true_and, ↓reduceIte, one_mul]
      by_cases h1 : j₁ = k₁
      · subst h1
        have heq : (σ j₂ = p) ↔ (j₂ = σ_inv p) :=
          ⟨fun h ↦ by rw [← h, hσ_left], fun h ↦ by rw [h, hσ_right]⟩
        simp [heq]
      · simp [h1]
    · rintro ⟨m₁, m₂⟩ _ hm; simp [show ¬ (j₁ = m₁ ∧ σ j₂ = m₂) from fun ⟨rfl, rfl⟩ ↦ hm rfl]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hAinv_eBlock : ∀ p : Fin 6, A⁻¹ * eBlock p = eBlock (σ p) := by
    intro p; rw [hAinv_eq]; ext ⟨j₁, j₂⟩ ⟨k₁, _⟩
    simp only [Matrix.mul_apply, Ainv, eBlock, Matrix.of_apply]
    rw [Finset.sum_eq_single (k₁, p)]
    · by_cases h1 : j₁ = k₁ <;> by_cases h2 : j₂ = σ p <;> simp [h1, h2]
    · rintro ⟨m₁, m₂⟩ _ hm; simp [show ¬ (m₁ = k₁ ∧ m₂ = p) from fun ⟨rfl, rfl⟩ ↦ hm rfl]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have heBlock_orth : ∀ a b : Fin 6, (eBlock a)ᵀ * eBlock b = if a = b then 1 else 0 := by
    intro a b; ext ⟨k₁, k₂⟩ ⟨i₁, i₂⟩
    obtain rfl : k₂ = i₂ := Subsingleton.elim _ _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, eBlock, Matrix.of_apply]
    rw [Finset.sum_eq_single (k₁, a)]
    · by_cases hab : a = b
      · subst hab; by_cases hki : k₁ = i₁ <;> simp [hki, Matrix.one_apply, Prod.ext_iff]
      · simp [hab]
    · rintro ⟨j₁, j₂⟩ _ hj; simp [show ¬ (j₁ = k₁ ∧ j₂ = a) from fun ⟨rfl, rfl⟩ ↦ hj rfl]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hpair_orth : ∀ a b : Fin 6, a ≠ b →
      (rowBlock2 (eBlock a) (eBlock b))ᵀ * rowBlock2 (eBlock a) (eBlock b) = 1 := by
    intro a b hab
    rw [← blockTensorMatrix_blockTensorEntry
      ((rowBlock2 (eBlock a) (eBlock b))ᵀ * rowBlock2 (eBlock a) (eBlock b)),
      ← blockTensorMatrix_one 2 2 1]
    congr 1; ext r s; rw [blockTensorEntry_transpose_mul]
    fin_cases r <;> fin_cases s <;>
      simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, heBlock_orth, hab,
        Ne.symm hab]
  have hpair_disj : ∀ a b c d : Fin 6, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (rowBlock2 (eBlock a) (eBlock b))ᵀ * rowBlock2 (eBlock c) (eBlock d) = 0 := by
    intro a b c d hac had hbc hbd
    rw [← blockTensorMatrix_blockTensorEntry
      ((rowBlock2 (eBlock a) (eBlock b))ᵀ * rowBlock2 (eBlock c) (eBlock d))]
    have hz : ∀ r s : Fin 2, blockTensorEntry
        ((rowBlock2 (eBlock a) (eBlock b))ᵀ * rowBlock2 (eBlock c) (eBlock d)) r s = 0 := by
      intro r s; rw [blockTensorEntry_transpose_mul]
      fin_cases r <;> fin_cases s <;>
        simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, heBlock_orth,
          hac, had, hbc, hbd]
    ext ⟨_, jp⟩ ⟨_, kp⟩
    rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply kp]
    rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
    rcases finProdFinEquiv.symm kp with ⟨s, k₂⟩
    rw [blockTensorMatrix_apply, hz r s]; rfl
  have hB_init : rowBlock2 B (A⁻¹ * B) = rowBlock2 (eBlock 2) (eBlock 4) := by
    change rowBlock2 (eBlock 2) (A⁻¹ * eBlock 2) = _; rw [hAinv_eBlock 2]; rfl
  have hqr0 := tensorQR_of_orth (hpair_orth 2 4 (by decide))
  have hpair0 : etbaaPair A B 0 = rowBlock2 (eBlock 2) (eBlock 4) := by
    rw [etbaaPair_zero_eq, hB_init, hqr0.1]
  have hR0 : IsUnit (etbaaR0 A B) := by rw [etbaaR0_def, hB_init]; exact hqr0.2.2
  have hwork0 : etbaaWork A B 0 = rowBlock2 (eBlock 3) (eBlock 5) := by
    rw [etbaaWork_def, hpair0, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one,
      hA_eBlock 2, hAinv_eBlock 4]; rfl
  have hmgs0 :
      etbaaMGSFinalRes (fun s : Fin 1 ↦ etbaaPair A B s) (etbaaWork A B 0) =
        rowBlock2 (eBlock 3) (eBlock 5) := by
    rw [hwork0, etbaaMGSFinalRes_def, show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl,
      etbaaMGSRes_succ, etbaaMGSCoeff_def]
    simp only [Fin.castSucc_zero, etbaaMGSRes_zero, Fin.val_zero]
    rw [hpair0, hpair_disj 2 4 3 5 (by decide) (by decide) (by decide) (by decide),
      Matrix.mul_zero, sub_zero]
  have hqr1 := tensorQR_of_orth (hpair_orth 3 5 (by decide))
  have hpair1 : etbaaPair A B 1 = rowBlock2 (eBlock 3) (eBlock 5) := by
    rw [etbaaPair_succ_eq, hmgs0, hqr1.1]
  have hsub0 : IsUnit (etbaaHSubBlock A B 0) := by rw [etbaaHSubBlock_def, hmgs0]; exact hqr1.2.2
  have hwork1 : etbaaWork A B 1 = rowBlock2 (eBlock 0) (eBlock 1) := by
    rw [etbaaWork_def, hpair1, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one,
      hA_eBlock 3, hAinv_eBlock 5]; rfl
  have hmgs1 :
      etbaaMGSFinalRes (fun s : Fin 2 ↦ etbaaPair A B s) (etbaaWork A B 1) =
        rowBlock2 (eBlock 0) (eBlock 1) := by
    rw [hwork1, etbaaMGSFinalRes_def, show (Fin.last 2 : Fin 3) = Fin.succ 1 from rfl,
      etbaaMGSRes_succ, etbaaMGSCoeff_def]
    have hres1 :
        etbaaMGSRes (fun s : Fin 2 ↦ etbaaPair A B s) (rowBlock2 (eBlock 0) (eBlock 1))
          (Fin.castSucc 1) = rowBlock2 (eBlock 0) (eBlock 1) := by
      rw [Fin.castSucc_one, show (1 : Fin 3) = Fin.succ 0 from rfl, etbaaMGSRes_succ,
        etbaaMGSCoeff_def]
      simp only [Fin.castSucc_zero, etbaaMGSRes_zero, Fin.val_zero]
      rw [hpair0, hpair_disj 2 4 0 1 (by decide) (by decide) (by decide) (by decide),
        Matrix.mul_zero, sub_zero]
    simp only [Fin.val_one]
    rw [hres1, hpair1, hpair_disj 3 5 0 1 (by decide) (by decide) (by decide) (by decide),
      Matrix.mul_zero, sub_zero]
  have hqr2 := tensorQR_of_orth (hpair_orth 0 1 (by decide))
  have hsub1 : IsUnit (etbaaHSubBlock A B 1) := by rw [etbaaHSubBlock_def, hmgs1]; exact hqr2.2.2
  have hh : ∀ r < 2, IsUnit (etbaaHSubBlock A B r) := fun r hr ↦ by
    interval_cases r
    · exact hsub0
    · exact hsub1
  obtain ⟨hdec1, hdec2⟩ := etbaa_decomp hA B hR0 hh
  exact ⟨A, B, hA, hnot_diag, hR0, hh,
    etbaaBasis_succ_transpose_mul_self A B hR0 hh, hdec1, hdec2⟩

end Papers.arxiv_2305_09361
