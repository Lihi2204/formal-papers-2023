module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Damadi, Golnaz Moharrer, Mostafa
   Cham, "The Backpropagation algorithm for a math student", arXiv:2301.09977 (v1),
   https://arxiv.org/abs/2301.09977v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ToeplitzConvolution

/-!
# 2D Valid Convolution as Doubly Block-Toeplitz Matrix Multiplication

This module formalizes Subsection 3.5 (*Convolution as matrix multiplication*,
`IJCNN2023_conference.tex:1006-1056`) of `arXiv:2301.09977v1` by specializing and recalling the
canonical definitions and theorems from
`PaperLib.NumericalAnalysis.LinearAlgebra.ToeplitzConvolution`:

1. **2D valid convolution (`conv2dValid`, `conv2dAsLayer`)**: recalls `Matrix.conv2dValid`, the
   bridge `NeuralNetwork.conv2dAsLayer`, and `NeuralNetwork.conv2dValid_eq_conv2DLayer_validEval`.
2. **Doubly block-Toeplitz matrix (`toep2d`, `toep2d_shift_invariant`)**: recalls `Matrix.toep2d`
   and its simultaneous shift-invariance property `Matrix.toep2d_shift_invariant`.
3. **Subsection 3.5 Lemma 1 (`vecRow_conv2dValid_eq_toep2d_mulVec`)**: recalls
   `Matrix.vecRow_conv2dValid_eq_toep2d_mulVec` (`Vec((X * K)ᵀ) = Teop(K) *ᵥ Vec(Xᵀ)`).
4. **Explicit `3 × 3` input with `2 × 2` kernel example (`toep2d_3x3_2x2`)**: constructs the
   explicit `4 × 9` doubly block-Toeplitz matrix for a `2 × 2` filter on a `3 × 3` input, proves
   `toep2d_three_two_eq` equating it with `Matrix.toep2d`, and derives
   `vecRow_conv2dValid_three_two_eq` and `toep2d_3x3_2x2_mulVec_vecRow`.
5. **Subsection 3.5 Lemma 2 (`convFilterAffineLayer`, `multiFilterConvAffineLayer`)**: recalls
   `NeuralNetwork.convFilterAffineLayer`, `NeuralNetwork.convFilterAffineLayer_eval`,
   `NeuralNetwork.multiFilterConvAffineLayer`,
   `NeuralNetwork.multiFilterConvAffineLayer_eval_block`, and the concrete two-filter witness
   `NeuralNetwork.exists_multiFilterConvAffineLayer_witness`.

## Main declarations

- `Papers.arxiv_2301_09977.conv2dValid`, `Papers.arxiv_2301_09977.conv2dAsLayer`,
  `Papers.arxiv_2301_09977.conv2dValid_eq_conv2DLayer_validEval`
- `Papers.arxiv_2301_09977.toep2d`, `Papers.arxiv_2301_09977.toep2d_shift_invariant`
- `Papers.arxiv_2301_09977.vecRow_conv2dValid_eq_toep2d_mulVec`
- `Papers.arxiv_2301_09977.toep2d_3x3_2x2`, `Papers.arxiv_2301_09977.toep2d_three_two_eq`,
  `Papers.arxiv_2301_09977.vecRow_conv2dValid_three_two_eq`,
  `Papers.arxiv_2301_09977.toep2d_3x3_2x2_mulVec_vecRow`
- `Papers.arxiv_2301_09977.convFilterAffineLayer`,
  `Papers.arxiv_2301_09977.convFilterAffineLayer_eval`,
  `Papers.arxiv_2301_09977.multiFilterConvAffineLayer`,
  `Papers.arxiv_2301_09977.multiFilterConvAffineLayer_eval_block`,
  `Papers.arxiv_2301_09977.exists_multiFilterConvAffineLayer_witness`

## Source correspondence

From `IJCNN2023_conference.tex` (`arXiv:2301.09977v1`),
Subsection 3.5 (`Convolution as matrix multiplication`, lines 1006–1056):

- Lines 1008–1015 & `figures/convolution.tex`: `conv2dValid`, bridged to `NeuralNetwork.Conv2DLayer`
  via `conv2dAsLayer` and `conv2dValid_eq_conv2DLayer_validEval`.
- Subsection 3.5 Lemma 1 (lines 1017–1022): `toep2d`, `toep2d_shift_invariant`,
  `vecRow_conv2dValid_eq_toep2d_mulVec`.
- Lines 1028–1040 (`3 × 3` input and `2 × 2` kernel display): `toep2d_3x3_2x2`,
  `toep2d_three_two_eq`, `vecRow_conv2dValid_three_two_eq`, `toep2d_3x3_2x2_mulVec_vecRow`.
- Subsection 3.5 Lemma 2 (lines 1041–1055): `convFilterAffineLayer`,
  `convFilterAffineLayer_eval`, `multiFilterConvAffineLayer`,
  `multiFilterConvAffineLayer_eval_block`.

## Source notes

- In `IJCNN2023_conference.tex:1034-1035`, the display of the `4 × 9` Toeplitz matrix for a
  `2 × 2` filter on a `3 × 3` input drops a leading `0` in row 3 (`[0, 0, k₁, k₂, 0, k₃, k₄, 0, 0]`)
  and repeats that shifted row in row 4 (`[0, 0, 0, k₁, k₂, 0, k₃, k₄, 0]`). Shifting the `2 × 2`
  window to the bottom-left `(1, 0)` and bottom-right `(1, 1)` positions of the `3 × 3` input
  requires rows `[0, 0, 0, k₁, k₂, 0, k₃, k₄, 0]` and `[0, 0, 0, 0, k₁, k₂, 0, k₃, k₄]`, as
  defined in `toep2d_3x3_2x2` and proved equal to `toep2d` in `toep2d_three_two_eq`.
- In `IJCNN2023_conference.tex:1020`, the dimension statement writes `m_X, n_X, m_X, n_X ∈ ℕ` as a
  typographical repeat for `m_X, n_X, m_K, n_K ∈ ℕ`.
- In `IJCNN2023_conference.tex:1053`, `b_i = Vec(B_i)` (documented in
  `Papers/arxiv_2301_09977/README.md` under `## Formalization Notes` and witnessed in
  `ErrataWitnesses.lean`) corresponds to `Matrix.vecFin B_iᵀ` under our column-major
  `Matrix.vecFin` convention so that the bias vector stacks rows of `B_i` compatibly with
  `Vec((X * K_i)ᵀ)`.
-/

public section

namespace Papers.arxiv_2301_09977

open scoped Matrix
open PaperLib

/-! ### Valid 2D Convolution (`conv2dValid`) -/

section Conv2dValid

/-- Valid 2D convolution `(X * K)` of an `mX × nX` input matrix `X` with an `mK × nK` kernel `K`
(`0 < mK ≤ mX`, `0 < nK ≤ nX`), specializing `Matrix.conv2dValid` to `ℝ`. -/
abbrev conv2dValid {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : Matrix (Fin mX) (Fin nX) ℝ) (K : Matrix (Fin mK) (Fin nK) ℝ) :
    Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ :=
  Matrix.conv2dValid hmK hnK hm hn X K

/-- Packages a 2D kernel matrix `K : Matrix (Fin mK) (Fin nK) ℝ` as a single-channel, zero-bias
`NeuralNetwork.Conv2DLayer 1 1 mK nK`, recalling `NeuralNetwork.conv2dAsLayer`. -/
abbrev conv2dAsLayer {mK nK : ℕ} (K : Matrix (Fin mK) (Fin nK) ℝ) :
    NeuralNetwork.Conv2DLayer 1 1 mK nK :=
  NeuralNetwork.conv2dAsLayer K

/-- `conv2dValid` agrees entrywise with valid-mode evaluation of `conv2dAsLayer K` on the
single-channel tensor `(fun r c _ ↦ X r c)`. -/
theorem conv2dValid_eq_conv2DLayer_validEval {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : Matrix (Fin mX) (Fin nX) ℝ) (K : Matrix (Fin mK) (Fin nK) ℝ)
    (i : Fin (mX - mK + 1)) (j : Fin (nX - nK + 1)) :
    conv2dValid hmK hnK hm hn X K i j =
      (conv2dAsLayer K).validEval (fun r c _ ↦ X r c)
        ⟨i.val, by rw [NeuralNetwork.validOutDim_def]; omega⟩
        ⟨j.val, by rw [NeuralNetwork.validOutDim_def]; omega⟩
        0 :=
  NeuralNetwork.conv2dValid_eq_conv2DLayer_validEval hmK hnK hm hn X K i j

end Conv2dValid

/-! ### Doubly Block-Toeplitz Convolution Matrix (`toep2d`) and Subsection 3.5 Lemma 1 -/

section Toep2dAndLemma1

/-- The `((mX - mK + 1) * (nX - nK + 1)) × (mX * nX)` doubly block-Toeplitz matrix `Teop(K)`
representing valid 2D convolution by an `mK × nK` filter `K` on an `mX × nX` input,
specializing `Matrix.toep2d` to `ℝ`. -/
abbrev toep2d {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Matrix (Fin mK) (Fin nK) ℝ) :
    Matrix (Fin ((mX - mK + 1) * (nX - nK + 1))) (Fin (mX * nX)) ℝ :=
  Matrix.toep2d hmK hnK hm hn K

/-- **Doubly block-Toeplitz diagonal-constant property**: simultaneously translating output
coordinates `(i, j)` and input coordinates `(r, c)` by `(Δr, Δc)` leaves the entry of `toep2d`
unchanged. -/
theorem toep2d_shift_invariant {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Matrix (Fin mK) (Fin nK) ℝ)
    (i i' : Fin (mX - mK + 1)) (j j' : Fin (nX - nK + 1))
    (r r' : Fin mX) (c c' : Fin nX) (Δr Δc : ℕ)
    (hi : i'.val = i.val + Δr) (hr : r'.val = r.val + Δr)
    (hj : j'.val = j.val + Δc) (hc : c'.val = c.val + Δc) :
    toep2d hmK hnK hm hn K (finProdFinEquiv (i', j')) (finProdFinEquiv (r', c')) =
      toep2d hmK hnK hm hn K (finProdFinEquiv (i, j)) (finProdFinEquiv (r, c)) :=
  Matrix.toep2d_shift_invariant hmK hnK hm hn K i i' j j' r r' c c' Δr Δc hi hr hj hc

/-- **Subsection 3.5 Lemma 1** (`IJCNN2023_conference.tex:1017-1022`): for any `mX × nX` input
matrix `X` and `mK × nK` filter `K` (`0 < mK ≤ mX`, `0 < nK ≤ nX`), the row-major vectorization
of the valid 2D convolution `conv2dValid` equals the matrix-vector product of the doubly
block-Toeplitz matrix `toep2d` with `Matrix.vecFin Xᵀ`. -/
theorem vecRow_conv2dValid_eq_toep2d_mulVec {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : Matrix (Fin mX) (Fin nX) ℝ) (K : Matrix (Fin mK) (Fin nK) ℝ) :
    Matrix.vecFin (conv2dValid hmK hnK hm hn X K)ᵀ =
      (toep2d hmK hnK hm hn K).mulVec (Matrix.vecFin Xᵀ) :=
  Matrix.vecRow_conv2dValid_eq_toep2d_mulVec hmK hnK hm hn X K

end Toep2dAndLemma1

/-! ### Explicit `3 × 3` Input with `2 × 2` Kernel Verification -/

section Example3x3

/-- Explicit `4 × 9` doubly block-Toeplitz matrix for a `2 × 2` filter `K` convolved with a
`3 × 3` input matrix (`IJCNN2023_conference.tex:1028-1040`, with corrected rows 3 and 4). -/
def toep2d_3x3_2x2 (K : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 9) ℝ :=
  !![K 0 0, K 0 1, 0,     K 1 0, K 1 1, 0,     0,     0,     0;
     0,     K 0 0, K 0 1, 0,     K 1 0, K 1 1, 0,     0,     0;
     0,     0,     0,     K 0 0, K 0 1, 0,     K 1 0, K 1 1, 0;
     0,     0,     0,     0,     K 0 0, K 0 1, 0,     K 1 0, K 1 1]

/-- Definitional formula for `toep2d_3x3_2x2`. -/
lemma toep2d_3x3_2x2_def (K : Matrix (Fin 2) (Fin 2) ℝ) :
    toep2d_3x3_2x2 K =
      !![K 0 0, K 0 1, 0,     K 1 0, K 1 1, 0,     0,     0,     0;
         0,     K 0 0, K 0 1, 0,     K 1 0, K 1 1, 0,     0,     0;
         0,     0,     0,     K 0 0, K 0 1, 0,     K 1 0, K 1 1, 0;
         0,     0,     0,     0,     K 0 0, K 0 1, 0,     K 1 0, K 1 1] := by
  unfold toep2d_3x3_2x2
  rfl

/-- For `mX = nX = 3` and `mK = nK = 2`, the general doubly block-Toeplitz matrix `toep2d`
coincides entrywise with the explicit `4 × 9` matrix `toep2d_3x3_2x2 K`. -/
theorem toep2d_three_two_eq (K : Matrix (Fin 2) (Fin 2) ℝ) :
    toep2d (by omega : 0 < 2) (by omega : 0 < 2) (by omega : 2 ≤ 3) (by omega : 2 ≤ 3) K =
      toep2d_3x3_2x2 K := by
  ext outIdx inIdx
  fin_cases outIdx <;> fin_cases inIdx <;>
    simp [Matrix.toep2d_apply, toep2d_3x3_2x2, finProdFinEquiv]

/-- Specialization of Subsection 3.5 Lemma 1 to a `3 × 3` input `X` and `2 × 2` kernel `K`:
`Vec((X * K)ᵀ) = toep2d_3x3_2x2 K *ᵥ Vec(Xᵀ)`. -/
theorem vecRow_conv2dValid_three_two_eq
    (X : Matrix (Fin 3) (Fin 3) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.vecFin (conv2dValid (by omega : 0 < 2) (by omega : 0 < 2)
      (by omega : 2 ≤ 3) (by omega : 2 ≤ 3) X K)ᵀ =
      (toep2d_3x3_2x2 K).mulVec (Matrix.vecFin Xᵀ) := by
  rw [← toep2d_three_two_eq]
  exact vecRow_conv2dValid_eq_toep2d_mulVec _ _ _ _ X K

/-- Explicit coordinate-by-coordinate evaluation of
`(toep2d_3x3_2x2 K).mulVec (Matrix.vecFin Xᵀ)` on a `3 × 3` input `X` and `2 × 2` filter `K`. -/
theorem toep2d_3x3_2x2_mulVec_vecRow
    (X : Matrix (Fin 3) (Fin 3) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    (toep2d_3x3_2x2 K).mulVec (Matrix.vecFin Xᵀ) =
      ![K 0 0 * X 0 0 + K 0 1 * X 0 1 + K 1 0 * X 1 0 + K 1 1 * X 1 1,
        K 0 0 * X 0 1 + K 0 1 * X 0 2 + K 1 0 * X 1 1 + K 1 1 * X 1 2,
        K 0 0 * X 1 0 + K 0 1 * X 1 1 + K 1 0 * X 2 0 + K 1 1 * X 2 1,
        K 0 0 * X 1 1 + K 0 1 * X 1 2 + K 1 0 * X 2 1 + K 1 1 * X 2 2] := by
  ext row
  fin_cases row <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, toep2d_3x3_2x2, Matrix.vecFin_apply,
      finProdFinEquiv, Fin.divNat, Fin.modNat, add_assoc]

end Example3x3

/-! ### Subsection 3.5 Lemma 2: Single- and Multi-Filter Convolutional Layers as Affine Layers -/

section Lemma2

/-- Single-filter 2D convolutional layer with filter `K` and bias matrix `B` packaged as a
`NeuralNetwork.AffineLayer` with weight `toep2d hmK hnK hm hn K` and bias `Matrix.vecFin Bᵀ`,
recalling `NeuralNetwork.convFilterAffineLayer`. -/
abbrev convFilterAffineLayer {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Matrix (Fin mK) (Fin nK) ℝ)
    (B : Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    NeuralNetwork.AffineLayer (mX * nX) ((mX - mK + 1) * (nX - nK + 1)) :=
  NeuralNetwork.convFilterAffineLayer hmK hnK hm hn K B

/-- Single-filter case of **Subsection 3.5 Lemma 2** (`IJCNN2023_conference.tex:1041-1055`):
evaluating `convFilterAffineLayer hmK hnK hm hn K B` on `Matrix.vecFin Xᵀ` produces
`Matrix.vecFin (conv2dValid hmK hnK hm hn X K + B)ᵀ`. -/
theorem convFilterAffineLayer_eval {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : Matrix (Fin mX) (Fin nX) ℝ) (K : Matrix (Fin mK) (Fin nK) ℝ)
    (B : Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    (convFilterAffineLayer hmK hnK hm hn K B).eval (Matrix.vecFin Xᵀ) =
      Matrix.vecFin (conv2dValid hmK hnK hm hn X K + B)ᵀ :=
  NeuralNetwork.convFilterAffineLayer_eval hmK hnK hm hn X K B

/-- Multi-filter 2D convolutional layer with `r` filters `K : Fin r → Matrix (Fin mK) (Fin nK) ℝ`
and bias matrices `B : Fin r → Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ`, stacked
vertically via `finProdFinEquiv` into a single `NeuralNetwork.AffineLayer`, recalling
`NeuralNetwork.multiFilterConvAffineLayer`. -/
abbrev multiFilterConvAffineLayer {r mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Fin r → Matrix (Fin mK) (Fin nK) ℝ)
    (B : Fin r → Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    NeuralNetwork.AffineLayer (mX * nX) (r * ((mX - mK + 1) * (nX - nK + 1))) :=
  NeuralNetwork.multiFilterConvAffineLayer hmK hnK hm hn K B

/-- **Subsection 3.5 Lemma 2** (`IJCNN2023_conference.tex:1041-1055`): for every filter index
`f : Fin r`, the `f`-th output block of `multiFilterConvAffineLayer` evaluated at `Matrix.vecFin Xᵀ`
equals `Matrix.vecFin (conv2dValid hmK hnK hm hn X (K f) + B f)ᵀ`. -/
theorem multiFilterConvAffineLayer_eval_block {r mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : Matrix (Fin mX) (Fin nX) ℝ)
    (K : Fin r → Matrix (Fin mK) (Fin nK) ℝ)
    (B : Fin r → Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ)
    (f : Fin r) :
    (fun outIdx ↦
      (multiFilterConvAffineLayer hmK hnK hm hn K B).eval (Matrix.vecFin Xᵀ)
        (finProdFinEquiv (f, outIdx))) =
      Matrix.vecFin (conv2dValid hmK hnK hm hn X (K f) + B f)ᵀ :=
  NeuralNetwork.multiFilterConvAffineLayer_eval_block hmK hnK hm hn X K B f

/-- Unconditional non-degenerate `2`-filter `3 × 3` / `2 × 2` witness for
`multiFilterConvAffineLayer` with distinct nonzero kernels and non-symmetric bias matrices,
recalling `NeuralNetwork.exists_multiFilterConvAffineLayer_witness`. -/
theorem exists_multiFilterConvAffineLayer_witness :
    ∃ (X : Matrix (Fin 3) (Fin 3) ℝ)
      (K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      K 0 ≠ 0 ∧ K 1 ≠ 0 ∧ K 0 ≠ K 1 ∧
      (B 0)ᵀ ≠ B 0 ∧ (B 1)ᵀ ≠ B 1 ∧
      (∀ f : Fin 2,
        (fun outIdx ↦
          (multiFilterConvAffineLayer (by omega : 0 < 2) (by omega : 0 < 2)
            (by omega : 2 ≤ 3) (by omega : 2 ≤ 3) K B).eval (Matrix.vecFin Xᵀ)
            (finProdFinEquiv (f, outIdx))) =
          Matrix.vecFin (conv2dValid (by omega : 0 < 2) (by omega : 0 < 2)
            (by omega : 2 ≤ 3) (by omega : 2 ≤ 3) X (K f) + B f)ᵀ) ∧
      (multiFilterConvAffineLayer (by omega : 0 < 2) (by omega : 0 < 2)
        (by omega : 2 ≤ 3) (by omega : 2 ≤ 3) K B).eval (Matrix.vecFin Xᵀ) ≠ 0 := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 0; 0, 0], !![0, 1; 0, 0]]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![0, 1; 0, 0], !![0, 0; 1, 0]]
  refine ⟨X, K, B, ?_, ?_, ?_, ?_, ?_,
    fun f ↦ multiFilterConvAffineLayer_eval_block _ _ _ _ X K B f, ?_⟩
  · intro h; have := congr_fun (congr_fun h 0) 0; norm_num [K] at this
  · intro h; have := congr_fun (congr_fun h 0) 1; norm_num [K] at this
  · intro h; have := congr_fun (congr_fun h 0) 0; norm_num [K] at this
  · intro h; have := congr_fun (congr_fun h 0) 1; norm_num [B] at this
  · intro h; have := congr_fun (congr_fun h 0) 1; norm_num [B] at this
  · intro h
    have h0 := congr_fun h (finProdFinEquiv ((0 : Fin 2), (0 : Fin 4)))
    have hblk := congr_fun
      (multiFilterConvAffineLayer_eval_block (by omega : 0 < 2) (by omega : 0 < 2)
        (by omega : 2 ≤ 3) (by omega : 2 ≤ 3) X K B 0) (0 : Fin 4)
    rw [hblk] at h0
    simp [X, K, B, Matrix.vecFin_apply, PaperLib.Matrix.conv2dValid_apply,
      finProdFinEquiv, Fin.divNat, Fin.modNat, Fin.sum_univ_two] at h0

end Lemma2

end Papers.arxiv_2301_09977
