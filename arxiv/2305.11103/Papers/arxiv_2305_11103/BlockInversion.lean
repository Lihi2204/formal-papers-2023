module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Thiru Senthil, "Blockwise inversion and
   algorithms for inverting large partitioned matrices", arXiv:2305.11103,
   https://arxiv.org/abs/2305.11103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Section 3: 2 × 2 Block Matrix Inversion Formulas

Formalization of Section 3 (`\label{sec:Block}`, lines 172–277) of R. Thiru Senthil,
*Blockwise inversion and algorithms for inverting large partitioned matrices*
(`arXiv:2305.11103`), over arbitrary commutative rings `[CommRing α]` with finite decidable
block index types:

1. **Schur complements (`schurComplementA`, `schurComplementD`, `schurComplementB`,
   `schurComplementC`)**: definitional/entrywise API, transpose laws, and determinant/unit
   equivalences for both principal-diagonal (`mA ⊕ mD`) and counter-diagonal (`mB ⊕ mC` vs
   `mC ⊕ mB`) $2 \times 2$ partitionings.
2. **Principal-diagonal block inversion (Eqs. `\ref{eq:a}` and `\ref{eq:d}`)**: specialization of
   `Matrix.inv_fromBlocks₁₁_eq` and `Matrix.inv_fromBlocks₂₂_eq`, unit criteria, and explicit left
   and right block-product inverse identities.
3. **Counter-diagonal block inversion (Eqs. `\ref{eq:matx1}`, `\ref{eq:b}`, and `\ref{eq:c}`)**:
   bilateral matrix product inverse identities `X * Y = 1` and `Y * X = 1` for arbitrary possibly
   distinct block index types `mB` and `mC`, `reindex` square-matrix specializations along
   `Equiv.sumComm mC mB`, and direct `Matrix.inv` formulas when `mB = mC`.
4. **Symmetric combined block inversion and transition identities (Eqs. `\ref{eq:ad}` and
   `\ref{eq:bc}`)**: equivalence `IsUnit S_A ↔ IsUnit S_D` (and `IsUnit S_B ↔ IsUnit S_C`),
   Woodbury-type block identities equating Eqs. `\ref{eq:a}`/`\ref{eq:d}` and
   `\ref{eq:b}`/`\ref{eq:c}`, and the symmetric simultaneous-inversion formulas.
5. **Non-vacuity and separation witnesses**: $2 \times 2$ and $4 \times 4$ permutation matrices
   for which every nontrivial contiguous principal-diagonal `(mA, mD)` partition has singular `A`
   and `D` while counter-diagonal partitioning succeeds, together with non-diagonal `4 × 4`,
   heterogeneous `5 × 5` (`Fin 2 ⊕ Fin 3`), and full-invertible `4 × 4` witnesses over `ℚ`.

## Main declarations

- `Papers.arxiv_2305_11103.schurComplementA`, `schurComplementD`, `schurComplementB`,
  `schurComplementC` with `_def`, `_apply`, and `_transpose` APIs.
- `Papers.arxiv_2305_11103.inv_fromBlocks_by_a`, `isUnit_fromBlocks_by_a`,
  `inv_fromBlocks_by_d`, `isUnit_fromBlocks_by_d`.
- `Papers.arxiv_2305_11103.fromBlocks_mul_invByB_eq_one`, `invByB_mul_fromBlocks_eq_one`,
  `inv_fromBlocks_reindex_by_b`, `inv_fromBlocks_by_b`, `fromBlocks_mul_invByC_eq_one`,
  `invByC_mul_fromBlocks_eq_one`, `inv_fromBlocks_reindex_by_c`, `inv_fromBlocks_by_c`.
- `Papers.arxiv_2305_11103.isUnit_schurComplementA_iff_schurComplementD`,
  `inv_schurComplementD_eq`, `inv_schurComplementA_eq`, `inv_fromBlocks_by_ad`,
  `isUnit_schurComplementB_iff_schurComplementC`, `inv_schurComplementC_eq`,
  `inv_schurComplementB_eq`, `fromBlocks_mul_invByBC_eq_one`, `invByBC_mul_fromBlocks_eq_one`,
  `inv_fromBlocks_reindex_by_bc`, `inv_fromBlocks_by_bc`.
- `Papers.arxiv_2305_11103.exists_perm2_principal_singular_counter_invertible`,
  `exists_perm4_principal_singular_counter_invertible`,
  `exists_counterDiag4_nontrivial_witness`, `exists_heteroCounterDiag_witness`,
  `exists_principalDiag4_ad_witness`.

## Source correspondence

- `invertorarticleJCAM.tex`, Section `\label{sec:Block}` (lines
  172–277):
  - Eq. `\ref{eq:matx}`: `Matrix.fromBlocks A B C D` on `(mA ⊕ mD) × (mA ⊕ mD)`.
  - Eq. `\ref{eq:a}`: `schurComplementA`, `isUnit_fromBlocks_by_a`, `inv_fromBlocks_by_a`,
    `fromBlocks_mul_invByA_eq_one`, `invByA_mul_fromBlocks_eq_one`.
  - Eq. `\ref{eq:d}`: `schurComplementD`, `isUnit_fromBlocks_by_d`, `inv_fromBlocks_by_d`,
    `fromBlocks_mul_invByD_eq_one`, `invByD_mul_fromBlocks_eq_one`.
  - Lines 217–224 (singular principal blocks on permutation matrices):
    `exists_perm2_principal_singular_counter_invertible`,
    `exists_perm4_principal_singular_counter_invertible`.
  - Eq. `\ref{eq:matx1}`: `Matrix.fromBlocks A B C D` on `(mB ⊕ mC) × (mC ⊕ mB)`.
  - Eq. `\ref{eq:b}`: `schurComplementB`, `fromBlocks_mul_invByB_eq_one`,
    `invByB_mul_fromBlocks_eq_one`, `inv_fromBlocks_reindex_by_b`, `inv_fromBlocks_by_b`.
  - Eq. `\ref{eq:c}`: `schurComplementC`, `fromBlocks_mul_invByC_eq_one`,
    `invByC_mul_fromBlocks_eq_one`, `inv_fromBlocks_reindex_by_c`, `inv_fromBlocks_by_c`.
  - Eq. `\ref{eq:ad}`: `isUnit_schurComplementA_iff_schurComplementD`,
    `inv_schurComplementD_eq`, `inv_schurComplementA_eq`, `inv_fromBlocks_by_ad`,
    `fromBlocks_mul_invByAD_eq_one`, `invByAD_mul_fromBlocks_eq_one`.
  - Eq. `\ref{eq:bc}`: `isUnit_schurComplementB_iff_schurComplementC`,
    `inv_schurComplementC_eq`, `inv_schurComplementB_eq`, `fromBlocks_mul_invByBC_eq_one`,
    `invByBC_mul_fromBlocks_eq_one`, `inv_fromBlocks_reindex_by_bc`, `inv_fromBlocks_by_bc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

open Matrix

/-! ### 1. Schur complements and basic API -/

section SchurComplements

section Principal

variable {mA mD α : Type*} [Fintype mA] [DecidableEq mA] [CommRing α]

/-- The Schur complement `D - C * A⁻¹ * B` of the top-left square block `A` in `fromBlocks A B C D`.
-/
noncomputable def schurComplementA (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) : Matrix mD mD α :=
  D - C * A⁻¹ * B

/-- Definitional equality for `schurComplementA`. -/
theorem schurComplementA_def (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) : schurComplementA A B C D = D - C * A⁻¹ * B :=
  rfl

/-- Entrywise formula for `schurComplementA`. -/
@[simp, grind =]
theorem schurComplementA_apply (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) (i j : mD) :
    schurComplementA A B C D i j = D i j - (C * A⁻¹ * B) i j :=
  rfl

/-- Transpose of `schurComplementA` swaps and transposes the off-diagonal blocks. -/
theorem schurComplementA_transpose (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) :
    (schurComplementA A B C D)ᵀ = schurComplementA Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp only [schurComplementA_def, transpose_sub, transpose_mul, transpose_nonsing_inv,
    Matrix.mul_assoc]

end Principal

section PrincipalD

variable {mA mD α : Type*} [Fintype mD] [DecidableEq mD] [CommRing α]

/-- The Schur complement `A - B * D⁻¹ * C` of the bottom-right square block `D` in
`fromBlocks A B C D`. -/
noncomputable def schurComplementD (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) : Matrix mA mA α :=
  A - B * D⁻¹ * C

/-- Definitional equality for `schurComplementD`. -/
theorem schurComplementD_def (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) : schurComplementD A B C D = A - B * D⁻¹ * C :=
  rfl

/-- Entrywise formula for `schurComplementD`. -/
@[simp, grind =]
theorem schurComplementD_apply (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) (i j : mA) :
    schurComplementD A B C D i j = A i j - (B * D⁻¹ * C) i j :=
  rfl

/-- Transpose of `schurComplementD` swaps and transposes the off-diagonal blocks. -/
theorem schurComplementD_transpose (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) :
    (schurComplementD A B C D)ᵀ = schurComplementD Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp only [schurComplementD_def, transpose_sub, transpose_mul, transpose_nonsing_inv,
    Matrix.mul_assoc]

/-- Swapping block positions identifies `schurComplementA` and `schurComplementD`. -/
theorem schurComplementA_swap (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) : schurComplementA D C B A = schurComplementD A B C D :=
  rfl

end PrincipalD

section CounterB

variable {mB mC α : Type*} [Fintype mB] [DecidableEq mB] [CommRing α]

/-- The Schur complement `C - D * B⁻¹ * A` of the top-right square block `B` in the
counter-diagonal block matrix `fromBlocks A B C D : Matrix (mB ⊕ mC) (mC ⊕ mB) α`. -/
noncomputable def schurComplementB (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) : Matrix mC mC α :=
  C - D * B⁻¹ * A

/-- Definitional equality for `schurComplementB`. -/
theorem schurComplementB_def (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) : schurComplementB A B C D = C - D * B⁻¹ * A :=
  rfl

/-- Entrywise formula for `schurComplementB`. -/
@[simp, grind =]
theorem schurComplementB_apply (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) (i j : mC) :
    schurComplementB A B C D i j = C i j - (D * B⁻¹ * A) i j :=
  rfl

/-- Transpose of `schurComplementB`. -/
theorem schurComplementB_transpose (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) :
    (schurComplementB A B C D)ᵀ = schurComplementB Dᵀ Bᵀ Cᵀ Aᵀ := by
  simp only [schurComplementB_def, transpose_sub, transpose_mul, transpose_nonsing_inv,
    Matrix.mul_assoc]

/-- Counter-diagonal `schurComplementB` equals `schurComplementA` on the column-swapped block
matrix `fromBlocks B A D C`. -/
theorem schurComplementB_eq_schurComplementA (A : Matrix mB mC α) (B : Matrix mB mB α)
    (C : Matrix mC mC α) (D : Matrix mC mB α) :
    schurComplementB A B C D = schurComplementA B A D C :=
  rfl

end CounterB

section CounterC

variable {mB mC α : Type*} [Fintype mC] [DecidableEq mC] [CommRing α]

/-- The Schur complement `B - A * C⁻¹ * D` of the bottom-left square block `C` in the
counter-diagonal block matrix `fromBlocks A B C D : Matrix (mB ⊕ mC) (mC ⊕ mB) α`. -/
noncomputable def schurComplementC (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) : Matrix mB mB α :=
  B - A * C⁻¹ * D

/-- Definitional equality for `schurComplementC`. -/
theorem schurComplementC_def (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) : schurComplementC A B C D = B - A * C⁻¹ * D :=
  rfl

/-- Entrywise formula for `schurComplementC`. -/
@[simp, grind =]
theorem schurComplementC_apply (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) (i j : mB) :
    schurComplementC A B C D i j = B i j - (A * C⁻¹ * D) i j :=
  rfl

/-- Transpose of `schurComplementC`. -/
theorem schurComplementC_transpose (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) :
    (schurComplementC A B C D)ᵀ = schurComplementC Dᵀ Bᵀ Cᵀ Aᵀ := by
  simp only [schurComplementC_def, transpose_sub, transpose_mul, transpose_nonsing_inv,
    Matrix.mul_assoc]

/-- Counter-diagonal `schurComplementC` equals `schurComplementD` on the column-swapped block
matrix `fromBlocks B A D C`. -/
theorem schurComplementC_eq_schurComplementD (A : Matrix mB mC α) (B : Matrix mB mB α)
    (C : Matrix mC mC α) (D : Matrix mC mB α) :
    schurComplementC A B C D = schurComplementD B A D C :=
  rfl

end CounterC

end SchurComplements

/-! ### 2. Principal-diagonal block inversion (Eqs. a and d) -/

section PrincipalInversion

variable {mA mD α : Type*} [Fintype mA] [Fintype mD] [DecidableEq mA] [DecidableEq mD] [CommRing α]

/-- Determinant formula for `fromBlocks A B C D` expanded around an invertible top-left block `A`.
-/
theorem det_fromBlocks_by_a (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) (hA : IsUnit A) :
    (fromBlocks A B C D).det = A.det * (schurComplementA A B C D).det := by
  cases hA.nonempty_invertible
  simpa only [schurComplementA_def, invOf_eq_nonsing_inv] using det_fromBlocks₁₁ A B C D

/-- Determinant formula for `fromBlocks A B C D` expanded around an invertible bottom-right block
`D`. -/
theorem det_fromBlocks_by_d (A : Matrix mA mA α) (B : Matrix mA mD α) (C : Matrix mD mA α)
    (D : Matrix mD mD α) (hD : IsUnit D) :
    (fromBlocks A B C D).det = D.det * (schurComplementD A B C D).det := by
  cases hD.nonempty_invertible
  simpa only [schurComplementD_def, invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A B C D

/-- When `A` is a unit, `fromBlocks A B C D` is a unit iff `schurComplementA A B C D` is a unit. -/
theorem isUnit_fromBlocks_iff_schurComplementA (A : Matrix mA mA α) (B : Matrix mA mD α)
    (C : Matrix mD mA α) (D : Matrix mD mD α) (hA : IsUnit A) :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (schurComplementA A B C D) := by
  cases hA.nonempty_invertible
  simpa only [schurComplementA_def, invOf_eq_nonsing_inv] using
    (isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := C) (D := D))

/-- When `D` is a unit, `fromBlocks A B C D` is a unit iff `schurComplementD A B C D` is a unit. -/
theorem isUnit_fromBlocks_iff_schurComplementD (A : Matrix mA mA α) (B : Matrix mA mD α)
    (C : Matrix mD mA α) (D : Matrix mD mD α) (hD : IsUnit D) :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (schurComplementD A B C D) := by
  cases hD.nonempty_invertible
  simpa only [schurComplementD_def, invOf_eq_nonsing_inv] using
    (isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := C) (D := D))

/-- Invertibility of `fromBlocks A B C D` when `A` and `schurComplementA A B C D` are units. -/
theorem isUnit_fromBlocks_by_a {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hSA : IsUnit (schurComplementA A B C D)) :
    IsUnit (fromBlocks A B C D) :=
  (isUnit_fromBlocks_iff_schurComplementA A B C D hA).mpr hSA

/-- Invertibility of `fromBlocks A B C D` when `D` and `schurComplementD A B C D` are units. -/
theorem isUnit_fromBlocks_by_d {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hD : IsUnit D) (hSD : IsUnit (schurComplementD A B C D)) :
    IsUnit (fromBlocks A B C D) :=
  (isUnit_fromBlocks_iff_schurComplementD A B C D hD).mpr hSD

/-- Blockwise inverse formula using the top-left block `A` and its Schur complement
`S_A = D - C * A⁻¹ * B`. -/
theorem inv_fromBlocks_by_a {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hSA : IsUnit (schurComplementA A B C D)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (A⁻¹ + A⁻¹ * B * (schurComplementA A B C D)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
        (-((schurComplementA A B C D)⁻¹ * C * A⁻¹))
        (schurComplementA A B C D)⁻¹ := by
  simpa only [schurComplementA_def] using inv_fromBlocks₁₁_eq hA hSA

/-- Explicit right-inverse identity for the `A`-based blockwise inverse formula. -/
theorem fromBlocks_mul_invByA_eq_one {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hSA : IsUnit (schurComplementA A B C D)) :
    fromBlocks A B C D *
      fromBlocks (A⁻¹ + A⁻¹ * B * (schurComplementA A B C D)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
        (-((schurComplementA A B C D)⁻¹ * C * A⁻¹))
        (schurComplementA A B C D)⁻¹ = 1 := by
  rw [← inv_fromBlocks_by_a hA hSA]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_fromBlocks_by_a hA hSA))

/-- Explicit left-inverse identity for the `A`-based blockwise inverse formula. -/
theorem invByA_mul_fromBlocks_eq_one {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hSA : IsUnit (schurComplementA A B C D)) :
    fromBlocks (A⁻¹ + A⁻¹ * B * (schurComplementA A B C D)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
        (-((schurComplementA A B C D)⁻¹ * C * A⁻¹))
        (schurComplementA A B C D)⁻¹ *
      fromBlocks A B C D = 1 := by
  rw [← inv_fromBlocks_by_a hA hSA]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_fromBlocks_by_a hA hSA))

/-- Blockwise inverse formula using the bottom-right block `D` and its Schur complement
`S_D = A - B * D⁻¹ * C`. -/
theorem inv_fromBlocks_by_d {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hD : IsUnit D) (hSD : IsUnit (schurComplementD A B C D)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (schurComplementD A B C D)⁻¹
        (-((schurComplementD A B C D)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        (D⁻¹ + D⁻¹ * C * (schurComplementD A B C D)⁻¹ * B * D⁻¹) := by
  simpa only [schurComplementD_def] using inv_fromBlocks₂₂_eq hD hSD

/-- Explicit right-inverse identity for the `D`-based blockwise inverse formula. -/
theorem fromBlocks_mul_invByD_eq_one {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hD : IsUnit D) (hSD : IsUnit (schurComplementD A B C D)) :
    fromBlocks A B C D *
      fromBlocks (schurComplementD A B C D)⁻¹
        (-((schurComplementD A B C D)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        (D⁻¹ + D⁻¹ * C * (schurComplementD A B C D)⁻¹ * B * D⁻¹) = 1 := by
  rw [← inv_fromBlocks_by_d hD hSD]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_fromBlocks_by_d hD hSD))

/-- Explicit left-inverse identity for the `D`-based blockwise inverse formula. -/
theorem invByD_mul_fromBlocks_eq_one {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hD : IsUnit D) (hSD : IsUnit (schurComplementD A B C D)) :
    fromBlocks (schurComplementD A B C D)⁻¹
        (-((schurComplementD A B C D)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        (D⁻¹ + D⁻¹ * C * (schurComplementD A B C D)⁻¹ * B * D⁻¹) *
      fromBlocks A B C D = 1 := by
  rw [← inv_fromBlocks_by_d hD hSD]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_fromBlocks_by_d hD hSD))

end PrincipalInversion

/-! ### 3. Counter-diagonal block inversion (Eqs. b and c) -/

section CounterInversion

section ReindexHelpers

section Pure

variable {mB mC α : Type*}

private lemma reindex_sumComm_fromBlocks_right (A : Matrix mB mC α) (B : Matrix mB mB α)
    (C : Matrix mC mC α) (D : Matrix mC mB α) :
    (fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB) = fromBlocks B A D C := by
  ext (i | i) (j | j) <;> rfl

private lemma reindex_sumComm_fromBlocks_left (P : Matrix mB mB α) (Q : Matrix mB mC α)
    (R : Matrix mC mB α) (S : Matrix mC mC α) :
    (fromBlocks R S P Q).reindex (Equiv.sumComm mC mB) (Equiv.refl _) = fromBlocks P Q R S := by
  ext (i | i) (j | j) <;> rfl

end Pure

section Mul

variable {mB mC α : Type*} [Fintype mB] [Fintype mC] [CommRing α]

private lemma reindex_mul_reindex_sumComm (X : Matrix (mB ⊕ mC) (mC ⊕ mB) α)
    (Y : Matrix (mC ⊕ mB) (mB ⊕ mC) α) :
    X.reindex (Equiv.refl _) (Equiv.sumComm mC mB) *
      Y.reindex (Equiv.sumComm mC mB) (Equiv.refl _) = X * Y := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.sumComm mB mC) _ _ fun k ↦ rfl

private lemma reindex_sumComm_mul_reindex (Y : Matrix (mC ⊕ mB) (mB ⊕ mC) α)
    (X : Matrix (mB ⊕ mC) (mC ⊕ mB) α) :
    Y.reindex (Equiv.sumComm mC mB) (Equiv.refl _) *
      X.reindex (Equiv.refl _) (Equiv.sumComm mC mB) =
      (Y * X).reindex (Equiv.sumComm mC mB) (Equiv.sumComm mC mB) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    Matrix.mul_apply]

end Mul

section ReindexOne

variable {mB mC α : Type*} [DecidableEq mB] [DecidableEq mC] [Zero α] [One α]

private lemma eq_one_of_reindex_sumComm_eq_one {M : Matrix (mC ⊕ mB) (mC ⊕ mB) α}
    (h : M.reindex (Equiv.sumComm mC mB) (Equiv.sumComm mC mB) = 1) : M = 1 := by
  ext (i | i) (j | j)
  · simpa [Matrix.reindex_apply, Matrix.one_apply] using
      congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)
  · simpa [Matrix.reindex_apply, Matrix.one_apply] using
      congr_fun (congr_fun h (Sum.inr i)) (Sum.inl j)
  · simpa [Matrix.reindex_apply, Matrix.one_apply] using
      congr_fun (congr_fun h (Sum.inl i)) (Sum.inr j)
  · simpa [Matrix.reindex_apply, Matrix.one_apply] using
      congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)

end ReindexOne

end ReindexHelpers

section CounterOps

variable {mB mC α : Type*} [Fintype mB] [Fintype mC] [DecidableEq mB] [DecidableEq mC] [CommRing α]

/-- Right-inverse identity for the `B`-based counter-diagonal blockwise inverse formula over
arbitrary possibly distinct index types `mB` and `mC`. -/
theorem fromBlocks_mul_invByB_eq_one {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hB : IsUnit B) (hSB : IsUnit (schurComplementB A B C D)) :
    fromBlocks A B C D *
      fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (B⁻¹ + B⁻¹ * A * (schurComplementB A B C D)⁻¹ * D * B⁻¹)
        (-(B⁻¹ * A * (schurComplementB A B C D)⁻¹)) = 1 := by
  have h1 := fromBlocks_mul_invByA_eq_one (A := B) (B := A) (C := D) (D := C) hB
    (by simpa only [schurComplementB_eq_schurComplementA] using hSB)
  simp only [← schurComplementB_eq_schurComplementA] at h1
  rw [← reindex_sumComm_fromBlocks_right A B C D,
    ← reindex_sumComm_fromBlocks_left _ _ _ _,
    reindex_mul_reindex_sumComm] at h1
  exact h1

/-- Left-inverse identity for the `B`-based counter-diagonal blockwise inverse formula over
arbitrary possibly distinct index types `mB` and `mC`. -/
theorem invByB_mul_fromBlocks_eq_one {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hB : IsUnit B) (hSB : IsUnit (schurComplementB A B C D)) :
    fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (B⁻¹ + B⁻¹ * A * (schurComplementB A B C D)⁻¹ * D * B⁻¹)
        (-(B⁻¹ * A * (schurComplementB A B C D)⁻¹)) *
      fromBlocks A B C D = 1 := by
  have h1 := invByA_mul_fromBlocks_eq_one (A := B) (B := A) (C := D) (D := C) hB
    (by simpa only [schurComplementB_eq_schurComplementA] using hSB)
  simp only [← schurComplementB_eq_schurComplementA] at h1
  rw [← reindex_sumComm_fromBlocks_right A B C D,
    ← reindex_sumComm_fromBlocks_left _ _ _ _,
    reindex_sumComm_mul_reindex] at h1
  exact eq_one_of_reindex_sumComm_eq_one h1

/-- Determinant formula for the column-reindexed counter-diagonal block matrix around an
invertible top-right block `B`. -/
theorem det_fromBlocks_reindex_by_b (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) (hB : IsUnit B) :
    ((fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB)).det =
      B.det * (schurComplementB A B C D).det := by
  rw [reindex_sumComm_fromBlocks_right, det_fromBlocks_by_a B A D C hB,
    schurComplementB_eq_schurComplementA]

/-- Invertibility of the column-reindexed counter-diagonal block matrix when `B` and
`schurComplementB A B C D` are units. -/
theorem isUnit_fromBlocks_reindex_by_b {A : Matrix mB mC α} {B : Matrix mB mB α}
    {C : Matrix mC mC α} {D : Matrix mC mB α} (hB : IsUnit B)
    (hSB : IsUnit (schurComplementB A B C D)) :
    IsUnit ((fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB)) := by
  rw [reindex_sumComm_fromBlocks_right]
  exact isUnit_fromBlocks_by_a hB hSB

/-- `Matrix.inv` formula for the column-reindexed counter-diagonal block matrix using `B` and
`schurComplementB A B C D` for arbitrary possibly distinct `mB` and `mC`. -/
theorem inv_fromBlocks_reindex_by_b {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hB : IsUnit B) (hSB : IsUnit (schurComplementB A B C D)) :
    ((fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB))⁻¹ =
      (fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (B⁻¹ + B⁻¹ * A * (schurComplementB A B C D)⁻¹ * D * B⁻¹)
        (-(B⁻¹ * A * (schurComplementB A B C D)⁻¹))).reindex (Equiv.sumComm mC mB)
        (Equiv.refl _) := by
  refine inv_eq_right_inv ?_
  rw [reindex_mul_reindex_sumComm]
  exact fromBlocks_mul_invByB_eq_one hB hSB

/-- Right-inverse identity for the `C`-based counter-diagonal blockwise inverse formula over
arbitrary possibly distinct index types `mB` and `mC`. -/
theorem fromBlocks_mul_invByC_eq_one {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hC : IsUnit C) (hSC : IsUnit (schurComplementC A B C D)) :
    fromBlocks A B C D *
      fromBlocks (-(C⁻¹ * D * (schurComplementC A B C D)⁻¹))
        (C⁻¹ + C⁻¹ * D * (schurComplementC A B C D)⁻¹ * A * C⁻¹)
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) = 1 := by
  have h1 := fromBlocks_mul_invByD_eq_one (A := B) (B := A) (C := D) (D := C) hC
    (by simpa only [schurComplementC_eq_schurComplementD] using hSC)
  simp only [← schurComplementC_eq_schurComplementD] at h1
  rw [← reindex_sumComm_fromBlocks_right A B C D,
    ← reindex_sumComm_fromBlocks_left _ _ _ _,
    reindex_mul_reindex_sumComm] at h1
  exact h1

/-- Left-inverse identity for the `C`-based counter-diagonal blockwise inverse formula over
arbitrary possibly distinct index types `mB` and `mC`. -/
theorem invByC_mul_fromBlocks_eq_one {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hC : IsUnit C) (hSC : IsUnit (schurComplementC A B C D)) :
    fromBlocks (-(C⁻¹ * D * (schurComplementC A B C D)⁻¹))
        (C⁻¹ + C⁻¹ * D * (schurComplementC A B C D)⁻¹ * A * C⁻¹)
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) *
      fromBlocks A B C D = 1 := by
  have h1 := invByD_mul_fromBlocks_eq_one (A := B) (B := A) (C := D) (D := C) hC
    (by simpa only [schurComplementC_eq_schurComplementD] using hSC)
  simp only [← schurComplementC_eq_schurComplementD] at h1
  rw [← reindex_sumComm_fromBlocks_right A B C D,
    ← reindex_sumComm_fromBlocks_left _ _ _ _,
    reindex_sumComm_mul_reindex] at h1
  exact eq_one_of_reindex_sumComm_eq_one h1

/-- Determinant formula for the column-reindexed counter-diagonal block matrix around an
invertible bottom-left block `C`. -/
theorem det_fromBlocks_reindex_by_c (A : Matrix mB mC α) (B : Matrix mB mB α) (C : Matrix mC mC α)
    (D : Matrix mC mB α) (hC : IsUnit C) :
    ((fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB)).det =
      C.det * (schurComplementC A B C D).det := by
  rw [reindex_sumComm_fromBlocks_right, det_fromBlocks_by_d B A D C hC,
    schurComplementC_eq_schurComplementD]

/-- Invertibility of the column-reindexed counter-diagonal block matrix when `C` and
`schurComplementC A B C D` are units. -/
theorem isUnit_fromBlocks_reindex_by_c {A : Matrix mB mC α} {B : Matrix mB mB α}
    {C : Matrix mC mC α} {D : Matrix mC mB α} (hC : IsUnit C)
    (hSC : IsUnit (schurComplementC A B C D)) :
    IsUnit ((fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB)) := by
  rw [reindex_sumComm_fromBlocks_right]
  exact isUnit_fromBlocks_by_d hC hSC

/-- `Matrix.inv` formula for the column-reindexed counter-diagonal block matrix using `C` and
`schurComplementC A B C D` for arbitrary possibly distinct `mB` and `mC`. -/
theorem inv_fromBlocks_reindex_by_c {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hC : IsUnit C) (hSC : IsUnit (schurComplementC A B C D)) :
    ((fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB))⁻¹ =
      (fromBlocks (-(C⁻¹ * D * (schurComplementC A B C D)⁻¹))
        (C⁻¹ + C⁻¹ * D * (schurComplementC A B C D)⁻¹ * A * C⁻¹)
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹))).reindex (Equiv.sumComm mC mB)
        (Equiv.refl _) := by
  refine inv_eq_right_inv ?_
  rw [reindex_mul_reindex_sumComm]
  exact fromBlocks_mul_invByC_eq_one hC hSC

end CounterOps

section SameShape

variable {m α : Type*} [Fintype m] [DecidableEq m] [CommRing α]

/-- Square specialization (`mB = mC`) of invertibility via `B` and `schurComplementB`. -/
theorem isUnit_fromBlocks_by_b {A B C D : Matrix m m α} (hB : IsUnit B)
    (hSB : IsUnit (schurComplementB A B C D)) : IsUnit (fromBlocks A B C D) :=
  (isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (fromBlocks_mul_invByB_eq_one hB hSB))

/-- Square specialization (`mB = mC`) of the `B`-based counter-diagonal blockwise inverse formula.
-/
theorem inv_fromBlocks_by_b {A B C D : Matrix m m α} (hB : IsUnit B)
    (hSB : IsUnit (schurComplementB A B C D)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (B⁻¹ + B⁻¹ * A * (schurComplementB A B C D)⁻¹ * D * B⁻¹)
        (-(B⁻¹ * A * (schurComplementB A B C D)⁻¹)) :=
  inv_eq_right_inv (fromBlocks_mul_invByB_eq_one hB hSB)

/-- Square specialization (`mB = mC`) of invertibility via `C` and `schurComplementC`. -/
theorem isUnit_fromBlocks_by_c {A B C D : Matrix m m α} (hC : IsUnit C)
    (hSC : IsUnit (schurComplementC A B C D)) : IsUnit (fromBlocks A B C D) :=
  (isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (fromBlocks_mul_invByC_eq_one hC hSC))

/-- Square specialization (`mB = mC`) of the `C`-based counter-diagonal blockwise inverse formula.
-/
theorem inv_fromBlocks_by_c {A B C D : Matrix m m α} (hC : IsUnit C)
    (hSC : IsUnit (schurComplementC A B C D)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (-(C⁻¹ * D * (schurComplementC A B C D)⁻¹))
        (C⁻¹ + C⁻¹ * D * (schurComplementC A B C D)⁻¹ * A * C⁻¹)
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) :=
  inv_eq_right_inv (fromBlocks_mul_invByC_eq_one hC hSC)

end SameShape

end CounterInversion

/-! ### 4. Symmetric combined block inversion and transition identities (Eqs. ad and bc) -/

section CombinedAD

variable {mA mD α : Type*} [Fintype mA] [Fintype mD] [DecidableEq mA] [DecidableEq mD] [CommRing α]

/-- When both diagonal blocks `A` and `D` are units, `schurComplementA A B C D` is a unit iff
`schurComplementD A B C D` is a unit. -/
theorem isUnit_schurComplementA_iff_schurComplementD (A : Matrix mA mA α) (B : Matrix mA mD α)
    (C : Matrix mD mA α) (D : Matrix mD mD α) (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (schurComplementA A B C D) ↔ IsUnit (schurComplementD A B C D) :=
  (isUnit_fromBlocks_iff_schurComplementA A B C D hA).symm.trans
    (isUnit_fromBlocks_iff_schurComplementD A B C D hD)

/-- Woodbury-type identity relating `schurComplementD` to `schurComplementA` when `A`, `D`, and
`schurComplementA A B C D` are units. -/
theorem inv_schurComplementD_eq {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hD : IsUnit D)
    (hSA : IsUnit (schurComplementA A B C D)) :
    (schurComplementD A B C D)⁻¹ =
      A⁻¹ + A⁻¹ * B * (schurComplementA A B C D)⁻¹ * C * A⁻¹ := by
  have hSD : IsUnit (schurComplementD A B C D) :=
    (isUnit_schurComplementA_iff_schurComplementD A B C D hA hD).mp hSA
  have hEq := (inv_fromBlocks_by_d hD hSD).symm.trans (inv_fromBlocks_by_a hA hSA)
  exact (fromBlocks_inj.mp hEq).1

/-- Woodbury-type identity relating `schurComplementA` to `schurComplementD` when `A`, `D`, and
`schurComplementD A B C D` are units. -/
theorem inv_schurComplementA_eq {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hD : IsUnit D)
    (hSD : IsUnit (schurComplementD A B C D)) :
    (schurComplementA A B C D)⁻¹ =
      D⁻¹ + D⁻¹ * C * (schurComplementD A B C D)⁻¹ * B * D⁻¹ := by
  have hSA : IsUnit (schurComplementA A B C D) :=
    (isUnit_schurComplementA_iff_schurComplementD A B C D hA hD).mpr hSD
  have hEq := (inv_fromBlocks_by_a hA hSA).symm.trans (inv_fromBlocks_by_d hD hSD)
  exact (fromBlocks_inj.mp hEq).2.2.2

/-- Upper-right block compatibility identity `A⁻¹ * B * S_A⁻¹ = S_D⁻¹ * B * D⁻¹`. -/
theorem inv_mul_mul_inv_schurComplementA_eq {A : Matrix mA mA α} {B : Matrix mA mD α}
    {C : Matrix mD mA α} {D : Matrix mD mD α} (hA : IsUnit A) (hD : IsUnit D)
    (hSA : IsUnit (schurComplementA A B C D)) :
    A⁻¹ * B * (schurComplementA A B C D)⁻¹ = (schurComplementD A B C D)⁻¹ * B * D⁻¹ := by
  have hSD : IsUnit (schurComplementD A B C D) :=
    (isUnit_schurComplementA_iff_schurComplementD A B C D hA hD).mp hSA
  have hEq := (inv_fromBlocks_by_a hA hSA).symm.trans (inv_fromBlocks_by_d hD hSD)
  exact neg_inj.mp (fromBlocks_inj.mp hEq).2.1

/-- Lower-left block compatibility identity `D⁻¹ * C * S_D⁻¹ = S_A⁻¹ * C * A⁻¹`. -/
theorem inv_mul_mul_inv_schurComplementD_eq {A : Matrix mA mA α} {B : Matrix mA mD α}
    {C : Matrix mD mA α} {D : Matrix mD mD α} (hA : IsUnit A) (hD : IsUnit D)
    (hSD : IsUnit (schurComplementD A B C D)) :
    D⁻¹ * C * (schurComplementD A B C D)⁻¹ = (schurComplementA A B C D)⁻¹ * C * A⁻¹ := by
  have hSA : IsUnit (schurComplementA A B C D) :=
    (isUnit_schurComplementA_iff_schurComplementD A B C D hA hD).mpr hSD
  have hEq := (inv_fromBlocks_by_d hD hSD).symm.trans (inv_fromBlocks_by_a hA hSA)
  exact neg_inj.mp (fromBlocks_inj.mp hEq).2.2.1

/-- Explicit right-inverse identity for the symmetric `AD`-based blockwise inverse formula. -/
theorem fromBlocks_mul_invByAD_eq_one {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hD : IsUnit D)
    (hSA : IsUnit (schurComplementA A B C D)) (hSD : IsUnit (schurComplementD A B C D)) :
    fromBlocks A B C D *
      fromBlocks (schurComplementD A B C D)⁻¹
        (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
        (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        (schurComplementA A B C D)⁻¹ = 1 := by
  have hAdet := (isUnit_iff_isUnit_det _).mp hA
  have hDdet := (isUnit_iff_isUnit_det _).mp hD
  have hSAdet := (isUnit_iff_isUnit_det _).mp hSA
  have hSDdet := (isUnit_iff_isUnit_det _).mp hSD
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · calc A * (schurComplementD A B C D)⁻¹ + B * (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        = (A - B * D⁻¹ * C) * (schurComplementD A B C D)⁻¹ := by
            simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = schurComplementD A B C D * (schurComplementD A B C D)⁻¹ := rfl
      _ = 1 := mul_nonsing_inv _ hSDdet
  · calc A * (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹)) + B * (schurComplementA A B C D)⁻¹
        = -(A * A⁻¹ * B * (schurComplementA A B C D)⁻¹) + B * (schurComplementA A B C D)⁻¹ := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(B * (schurComplementA A B C D)⁻¹) + B * (schurComplementA A B C D)⁻¹ := by
            rw [mul_nonsing_inv _ hAdet, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  · calc C * (schurComplementD A B C D)⁻¹ + D * (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        = C * (schurComplementD A B C D)⁻¹ - D * D⁻¹ * C * (schurComplementD A B C D)⁻¹ := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
      _ = C * (schurComplementD A B C D)⁻¹ - C * (schurComplementD A B C D)⁻¹ := by
            rw [mul_nonsing_inv _ hDdet, Matrix.one_mul]
      _ = 0 := sub_self _
  · calc C * (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹)) + D * (schurComplementA A B C D)⁻¹
        = (D - C * A⁻¹ * B) * (schurComplementA A B C D)⁻¹ := by
            simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = schurComplementA A B C D * (schurComplementA A B C D)⁻¹ := rfl
      _ = 1 := mul_nonsing_inv _ hSAdet

/-- Explicit left-inverse identity for the symmetric `AD`-based blockwise inverse formula. -/
theorem invByAD_mul_fromBlocks_eq_one {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hD : IsUnit D)
    (hSA : IsUnit (schurComplementA A B C D)) (hSD : IsUnit (schurComplementD A B C D)) :
    fromBlocks (schurComplementD A B C D)⁻¹
        (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
        (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        (schurComplementA A B C D)⁻¹ *
      fromBlocks A B C D = 1 := by
  have hAdet := (isUnit_iff_isUnit_det _).mp hA
  have hDdet := (isUnit_iff_isUnit_det _).mp hD
  have hSAdet := (isUnit_iff_isUnit_det _).mp hSA
  have hSDdet := (isUnit_iff_isUnit_det _).mp hSD
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · calc (schurComplementD A B C D)⁻¹ * A + (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹)) * C
        = (schurComplementD A B C D)⁻¹ * A -
            ((schurComplementD A B C D)⁻¹ * B * D⁻¹) * C := by
            rw [inv_mul_mul_inv_schurComplementA_eq hA hD hSA, Matrix.neg_mul, sub_eq_add_neg]
      _ = (schurComplementD A B C D)⁻¹ * (A - B * D⁻¹ * C) := by
            simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = (schurComplementD A B C D)⁻¹ * schurComplementD A B C D := rfl
      _ = 1 := nonsing_inv_mul _ hSDdet
  · calc (schurComplementD A B C D)⁻¹ * B + (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹)) * D
        = (schurComplementD A B C D)⁻¹ * B -
            ((schurComplementD A B C D)⁻¹ * B * D⁻¹) * D := by
            rw [inv_mul_mul_inv_schurComplementA_eq hA hD hSA, Matrix.neg_mul, sub_eq_add_neg]
      _ = (schurComplementD A B C D)⁻¹ * B - (schurComplementD A B C D)⁻¹ * B := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hDdet, Matrix.mul_one]
      _ = 0 := sub_self _
  · calc (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹)) * A + (schurComplementA A B C D)⁻¹ * C
        = -((schurComplementA A B C D)⁻¹ * C * A⁻¹) * A + (schurComplementA A B C D)⁻¹ * C := by
            rw [inv_mul_mul_inv_schurComplementD_eq hA hD hSD]
      _ = -((schurComplementA A B C D)⁻¹ * C) + (schurComplementA A B C D)⁻¹ * C := by
            rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hAdet,
              Matrix.mul_one]
      _ = 0 := neg_add_cancel _
  · calc (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹)) * B + (schurComplementA A B C D)⁻¹ * D
        = -((schurComplementA A B C D)⁻¹ * C * A⁻¹) * B + (schurComplementA A B C D)⁻¹ * D := by
            rw [inv_mul_mul_inv_schurComplementD_eq hA hD hSD]
      _ = (schurComplementA A B C D)⁻¹ * (D - C * A⁻¹ * B) := by
            simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = (schurComplementA A B C D)⁻¹ * schurComplementA A B C D := rfl
      _ = 1 := nonsing_inv_mul _ hSAdet

/-- Symmetric blockwise inverse formula using both diagonal blocks `A`, `D` and both Schur
complements `S_A`, `S_D`. -/
theorem inv_fromBlocks_by_ad {A : Matrix mA mA α} {B : Matrix mA mD α} {C : Matrix mD mA α}
    {D : Matrix mD mD α} (hA : IsUnit A) (hD : IsUnit D)
    (hSA : IsUnit (schurComplementA A B C D)) (hSD : IsUnit (schurComplementD A B C D)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (schurComplementD A B C D)⁻¹
        (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
        (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        (schurComplementA A B C D)⁻¹ :=
  inv_eq_right_inv (fromBlocks_mul_invByAD_eq_one hA hD hSA hSD)

end CombinedAD

section CombinedBC

variable {mB mC α : Type*} [Fintype mB] [Fintype mC] [DecidableEq mB] [DecidableEq mC] [CommRing α]

/-- When both counter-diagonal square blocks `B` and `C` are units, `schurComplementB A B C D` is
a unit iff `schurComplementC A B C D` is a unit. -/
theorem isUnit_schurComplementB_iff_schurComplementC (A : Matrix mB mC α) (B : Matrix mB mB α)
    (C : Matrix mC mC α) (D : Matrix mC mB α) (hB : IsUnit B) (hC : IsUnit C) :
    IsUnit (schurComplementB A B C D) ↔ IsUnit (schurComplementC A B C D) :=
  isUnit_schurComplementA_iff_schurComplementD B A D C hB hC

/-- Woodbury-type identity relating `schurComplementC` to `schurComplementB` when `B`, `C`, and
`schurComplementB A B C D` are units. -/
theorem inv_schurComplementC_eq {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hB : IsUnit B) (hC : IsUnit C)
    (hSB : IsUnit (schurComplementB A B C D)) :
    (schurComplementC A B C D)⁻¹ =
      B⁻¹ + B⁻¹ * A * (schurComplementB A B C D)⁻¹ * D * B⁻¹ :=
  inv_schurComplementD_eq (A := B) (B := A) (C := D) (D := C) hB hC hSB

/-- Woodbury-type identity relating `schurComplementB` to `schurComplementC` when `B`, `C`, and
`schurComplementC A B C D` are units. -/
theorem inv_schurComplementB_eq {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hB : IsUnit B) (hC : IsUnit C)
    (hSC : IsUnit (schurComplementC A B C D)) :
    (schurComplementB A B C D)⁻¹ =
      C⁻¹ + C⁻¹ * D * (schurComplementC A B C D)⁻¹ * A * C⁻¹ :=
  inv_schurComplementA_eq (A := B) (B := A) (C := D) (D := C) hB hC hSC

/-- Upper-left compatibility identity `S_B⁻¹ * D * B⁻¹ = C⁻¹ * D * S_C⁻¹`. -/
theorem inv_schurComplementB_mul_mul_inv_eq {A : Matrix mB mC α} {B : Matrix mB mB α}
    {C : Matrix mC mC α} {D : Matrix mC mB α} (hB : IsUnit B) (hC : IsUnit C)
    (hSC : IsUnit (schurComplementC A B C D)) :
    (schurComplementB A B C D)⁻¹ * D * B⁻¹ = C⁻¹ * D * (schurComplementC A B C D)⁻¹ :=
  (inv_mul_mul_inv_schurComplementD_eq (A := B) (B := A) (C := D) (D := C) hB hC hSC).symm

/-- Lower-right compatibility identity `S_C⁻¹ * A * C⁻¹ = B⁻¹ * A * S_B⁻¹`. -/
theorem inv_schurComplementC_mul_mul_inv_eq {A : Matrix mB mC α} {B : Matrix mB mB α}
    {C : Matrix mC mC α} {D : Matrix mC mB α} (hB : IsUnit B) (hC : IsUnit C)
    (hSB : IsUnit (schurComplementB A B C D)) :
    (schurComplementC A B C D)⁻¹ * A * C⁻¹ = B⁻¹ * A * (schurComplementB A B C D)⁻¹ :=
  (inv_mul_mul_inv_schurComplementA_eq (A := B) (B := A) (C := D) (D := C) hB hC hSB).symm

/-- Right-inverse identity for the symmetric `BC`-based counter-diagonal inverse formula over
arbitrary possibly distinct index types `mB` and `mC`. -/
theorem fromBlocks_mul_invByBC_eq_one {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hB : IsUnit B) (hC : IsUnit C)
    (hSB : IsUnit (schurComplementB A B C D)) (hSC : IsUnit (schurComplementC A B C D)) :
    fromBlocks A B C D *
      fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) = 1 := by
  have h1 := fromBlocks_mul_invByAD_eq_one (A := B) (B := A) (C := D) (D := C) hB hC hSB hSC
  simp only [← schurComplementB_eq_schurComplementA,
    ← schurComplementC_eq_schurComplementD] at h1
  rw [← inv_schurComplementC_mul_mul_inv_eq hB hC hSB,
    ← inv_schurComplementB_mul_mul_inv_eq hB hC hSC,
    ← reindex_sumComm_fromBlocks_right A B C D,
    ← reindex_sumComm_fromBlocks_left _ _ _ _,
    reindex_mul_reindex_sumComm] at h1
  exact h1

/-- Left-inverse identity for the symmetric `BC`-based counter-diagonal inverse formula over
arbitrary possibly distinct index types `mB` and `mC`. -/
theorem invByBC_mul_fromBlocks_eq_one {A : Matrix mB mC α} {B : Matrix mB mB α} {C : Matrix mC mC α}
    {D : Matrix mC mB α} (hB : IsUnit B) (hC : IsUnit C)
    (hSB : IsUnit (schurComplementB A B C D)) (hSC : IsUnit (schurComplementC A B C D)) :
    fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) *
      fromBlocks A B C D = 1 := by
  have h1 := invByAD_mul_fromBlocks_eq_one (A := B) (B := A) (C := D) (D := C) hB hC hSB hSC
  simp only [← schurComplementB_eq_schurComplementA,
    ← schurComplementC_eq_schurComplementD] at h1
  rw [← inv_schurComplementC_mul_mul_inv_eq hB hC hSB,
    ← inv_schurComplementB_mul_mul_inv_eq hB hC hSC,
    ← reindex_sumComm_fromBlocks_right A B C D,
    ← reindex_sumComm_fromBlocks_left _ _ _ _,
    reindex_sumComm_mul_reindex] at h1
  exact eq_one_of_reindex_sumComm_eq_one h1

/-- `Matrix.inv` formula for the column-reindexed counter-diagonal block matrix using both `B`, `C`
and both Schur complements `S_B`, `S_C` for arbitrary possibly distinct `mB` and `mC`. -/
theorem inv_fromBlocks_reindex_by_bc {A : Matrix mB mC α} {B : Matrix mB mB α}
    {C : Matrix mC mC α} {D : Matrix mC mB α} (hB : IsUnit B) (hC : IsUnit C)
    (hSB : IsUnit (schurComplementB A B C D)) (hSC : IsUnit (schurComplementC A B C D)) :
    ((fromBlocks A B C D).reindex (Equiv.refl _) (Equiv.sumComm mC mB))⁻¹ =
      (fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹))).reindex (Equiv.sumComm mC mB)
        (Equiv.refl _) := by
  refine inv_eq_right_inv ?_
  rw [reindex_mul_reindex_sumComm]
  exact fromBlocks_mul_invByBC_eq_one hB hC hSB hSC

section SameShape

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Square specialization (`mB = mC`) of the symmetric `BC`-based counter-diagonal blockwise
inverse formula. -/
theorem inv_fromBlocks_by_bc {A B C D : Matrix m m α} (hB : IsUnit B) (hC : IsUnit C)
    (hSB : IsUnit (schurComplementB A B C D)) (hSC : IsUnit (schurComplementC A B C D)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
        (schurComplementB A B C D)⁻¹
        (schurComplementC A B C D)⁻¹
        (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) :=
  inv_eq_right_inv (fromBlocks_mul_invByBC_eq_one hB hC hSB hSC)

end SameShape

end CombinedBC

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- The `2 × 2` anti-diagonal permutation matrix over `ℚ`. -/
def perm2Matrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 1, 0]

/-- The `4 × 4` reversal permutation matrix over `ℚ`. -/
def perm4Matrix : Matrix (Fin 4) (Fin 4) ℚ :=
  of fun i j : Fin 4 ↦ if (i : ℕ) + (j : ℕ) = 3 then (1 : ℚ) else 0

/-- On the `2 × 2` swap permutation matrix, every nontrivial `2 × 2` principal-diagonal partition
yields non-invertible diagonal blocks `A` and `D`, whereas counter-diagonal partitioning yields
units `B`, `C`, `S_B`, `S_C` and computes the exact inverse. -/
theorem exists_perm2_principal_singular_counter_invertible :
    IsUnit perm2Matrix ∧
      (∀ (mA mD : Type) [Fintype mA] [Fintype mD] [DecidableEq mA] [DecidableEq mD]
          [Nonempty mA] [Nonempty mD] (e : mA ⊕ mD ≃ Fin 2),
        ¬ IsUnit (perm2Matrix.submatrix e e).toBlocks₁₁ ∧
        ¬ IsUnit (perm2Matrix.submatrix e e).toBlocks₂₂) ∧
      (let P := perm2Matrix.submatrix finSumFinEquiv finSumFinEquiv
       let A : Matrix (Fin 1) (Fin 1) ℚ := P.toBlocks₁₁
       let B : Matrix (Fin 1) (Fin 1) ℚ := P.toBlocks₁₂
       let C : Matrix (Fin 1) (Fin 1) ℚ := P.toBlocks₂₁
       let D : Matrix (Fin 1) (Fin 1) ℚ := P.toBlocks₂₂
       IsUnit B ∧ IsUnit C ∧ IsUnit (schurComplementB A B C D) ∧
         IsUnit (schurComplementC A B C D) ∧ P⁻¹ = P) := by
  have hUnit : IsUnit perm2Matrix := by
    refine (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (B := perm2Matrix) ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [perm2Matrix, Matrix.mul_apply]
  refine ⟨hUnit, ?_, ?_⟩
  · intro mA mD _ _ _ _ hneA hneD e
    have hcard : Fintype.card mA + Fintype.card mD = 2 := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr e
    have h1 : Fintype.card mA = 1 := by
      have := Fintype.card_pos (α := mA)
      have := Fintype.card_pos (α := mD)
      omega
    have h2 : Fintype.card mD = 1 := by omega
    obtain ⟨a⟩ := hneA
    obtain ⟨d⟩ := hneD
    have : Subsingleton mA := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have : Subsingleton mD := Fintype.card_le_one_iff_subsingleton.mp h2.le
    have hA0 : (perm2Matrix.submatrix e e).toBlocks₁₁ = 0 := by
      ext i j
      rw [Subsingleton.elim i a, Subsingleton.elim j a]
      change perm2Matrix (e (Sum.inl a)) (e (Sum.inl a)) = 0
      generalize e (Sum.inl a) = x
      fin_cases x <;> simp [perm2Matrix]
    have hD0 : (perm2Matrix.submatrix e e).toBlocks₂₂ = 0 := by
      ext i j
      rw [Subsingleton.elim i d, Subsingleton.elim j d]
      change perm2Matrix (e (Sum.inr d)) (e (Sum.inr d)) = 0
      generalize e (Sum.inr d) = y
      fin_cases y <;> simp [perm2Matrix]
    have : Nonempty mA := ⟨a⟩
    have : Nonempty mD := ⟨d⟩
    rw [hA0, hD0, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det,
      Matrix.det_zero, Matrix.det_zero]
    exact ⟨not_isUnit_zero, not_isUnit_zero⟩
  · dsimp only
    set P := perm2Matrix.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
      (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    have hB1 : P.toBlocks₁₂ = 1 := by
      ext i j; fin_cases i; fin_cases j
      norm_num [P, perm2Matrix, Matrix.toBlocks₁₂]
    have hC1 : P.toBlocks₂₁ = 1 := by
      ext i j; fin_cases i; fin_cases j
      norm_num [P, perm2Matrix, Matrix.toBlocks₂₁]
    have hA0 : P.toBlocks₁₁ = 0 := by
      ext i j; fin_cases i; fin_cases j
      norm_num [P, perm2Matrix, Matrix.toBlocks₁₁]
    have hD0 : P.toBlocks₂₂ = 0 := by
      ext i j; fin_cases i; fin_cases j
      norm_num [P, perm2Matrix, Matrix.toBlocks₂₂]
    have hB : IsUnit P.toBlocks₁₂ := by rw [hB1]; exact isUnit_one
    have hC : IsUnit P.toBlocks₂₁ := by rw [hC1]; exact isUnit_one
    have hSB : IsUnit (schurComplementB P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂) := by
      simp [schurComplementB, hA0, hB1, hC1, hD0, isUnit_one]
    have hSC : IsUnit (schurComplementC P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂) := by
      simp [schurComplementC, hA0, hB1, hC1, hD0, isUnit_one]
    refine ⟨hB, hC, hSB, hSC, ?_⟩
    rw [← fromBlocks_toBlocks P, inv_fromBlocks_by_bc hB hC hSB hSC]
    simp [schurComplementB, schurComplementC, hA0, hB1, hC1, hD0]

/-- On the `4 × 4` reversal permutation matrix `perm4Matrix`, every nontrivial contiguous
`2 × 2` principal partition `(k, l)` with `0 < k`, `0 < l`, `k + l = 4` produces non-invertible
blocks `A` and `D`, while counter-diagonal `2 × 2` blocking makes `B, C, S_B, S_C` units and
computes the exact inverse. -/
theorem exists_perm4_principal_singular_counter_invertible :
    IsUnit perm4Matrix ∧
      (∀ (k l : ℕ) (_hk : 0 < k) (_hl : 0 < l) (hkl : k + l = 4),
        let e : Fin k ⊕ Fin l ≃ Fin 4 := finSumFinEquiv.trans (finCongr hkl)
        ¬ IsUnit (perm4Matrix.submatrix e e).toBlocks₁₁ ∧
        ¬ IsUnit (perm4Matrix.submatrix e e).toBlocks₂₂) ∧
      (let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
       let P := perm4Matrix.submatrix e e
       IsUnit P.toBlocks₁₂ ∧ IsUnit P.toBlocks₂₁ ∧
         IsUnit (schurComplementB P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂) ∧
         IsUnit (schurComplementC P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂) ∧
         P⁻¹ = P) := by
  have hP4 : perm4Matrix * perm4Matrix = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [perm4Matrix, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hP4), ?_, ?_⟩
  · intro k l hk hl hkl
    have hk3 : k ≤ 3 := by omega
    interval_cases k
    · have hl3 : l = 3 := by omega
      subst hl3
      dsimp only
      rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
      have hd1 : (perm4Matrix.submatrix (finSumFinEquiv.trans (finCongr hkl))
          (finSumFinEquiv.trans (finCongr hkl))).toBlocks₁₁.det = 0 := by
        simp [perm4Matrix, Matrix.det_unique, Matrix.toBlocks₁₁, finSumFinEquiv, finCongr]
      have hd2 : (perm4Matrix.submatrix (finSumFinEquiv.trans (finCongr hkl))
          (finSumFinEquiv.trans (finCongr hkl))).toBlocks₂₂.det = 0 := by
        simp [perm4Matrix, Matrix.det_fin_three, Matrix.toBlocks₂₂, finSumFinEquiv, finCongr]
      rw [hd1, hd2]
      exact ⟨not_isUnit_zero, not_isUnit_zero⟩
    · have hl2 : l = 2 := by omega
      subst hl2
      dsimp only
      rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
      have hd1 : (perm4Matrix.submatrix (finSumFinEquiv.trans (finCongr hkl))
          (finSumFinEquiv.trans (finCongr hkl))).toBlocks₁₁.det = 0 := by
        simp [perm4Matrix, Matrix.det_fin_two, Matrix.toBlocks₁₁, finSumFinEquiv, finCongr]
      have hd2 : (perm4Matrix.submatrix (finSumFinEquiv.trans (finCongr hkl))
          (finSumFinEquiv.trans (finCongr hkl))).toBlocks₂₂.det = 0 := by
        simp [perm4Matrix, Matrix.det_fin_two, Matrix.toBlocks₂₂, finSumFinEquiv, finCongr]
      rw [hd1, hd2]
      exact ⟨not_isUnit_zero, not_isUnit_zero⟩
    · have hl1 : l = 1 := by omega
      subst hl1
      dsimp only
      rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
      have hd1 : (perm4Matrix.submatrix (finSumFinEquiv.trans (finCongr hkl))
          (finSumFinEquiv.trans (finCongr hkl))).toBlocks₁₁.det = 0 := by
        simp [perm4Matrix, Matrix.det_fin_three, Matrix.toBlocks₁₁, finSumFinEquiv, finCongr]
      have hd2 : (perm4Matrix.submatrix (finSumFinEquiv.trans (finCongr hkl))
          (finSumFinEquiv.trans (finCongr hkl))).toBlocks₂₂.det = 0 := by
        simp [perm4Matrix, Matrix.det_unique, Matrix.toBlocks₂₂, finSumFinEquiv, finCongr]
      rw [hd1, hd2]
      exact ⟨not_isUnit_zero, not_isUnit_zero⟩
  · dsimp only
    set P := perm4Matrix.submatrix (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
    have hA0 : P.toBlocks₁₁ = 0 := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals norm_num [P, perm4Matrix, Matrix.toBlocks₁₁]
    have hD0 : P.toBlocks₂₂ = 0 := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals norm_num [P, perm4Matrix, Matrix.toBlocks₂₂]
    have hB : P.toBlocks₁₂ = perm2Matrix := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals norm_num [P, perm4Matrix, perm2Matrix, Matrix.toBlocks₁₂]
    have hC : P.toBlocks₂₁ = perm2Matrix := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals norm_num [P, perm4Matrix, perm2Matrix, Matrix.toBlocks₂₁]
    have hP2u : IsUnit perm2Matrix := by
      refine (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (B := perm2Matrix) ?_)
      ext i j; fin_cases i <;> fin_cases j <;> simp [perm2Matrix, Matrix.mul_apply]
    have hBu : IsUnit P.toBlocks₁₂ := by rw [hB]; exact hP2u
    have hCu : IsUnit P.toBlocks₂₁ := by rw [hC]; exact hP2u
    have hSB : IsUnit (schurComplementB P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂) := by
      simpa [schurComplementB, hA0, hD0, hC] using hP2u
    have hSC : IsUnit (schurComplementC P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂) := by
      simpa [schurComplementC, hA0, hD0, hB] using hP2u
    refine ⟨hBu, hCu, hSB, hSC, ?_⟩
    have hP2inv : perm2Matrix⁻¹ = perm2Matrix := by
      refine inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [perm2Matrix, Matrix.mul_apply]
    rw [← fromBlocks_toBlocks P, inv_fromBlocks_by_bc hBu hCu hSB hSC]
    simp [schurComplementB, schurComplementC, hA0, hD0, hB, hC, hP2inv]

/-- Non-diagonal `4 × 4` witness over `ℚ` with nonzero singular `A, D` and nontrivial Schur
complements `S_B ≠ C`, `S_C ≠ B`, where all counter-diagonal formulas succeed and agree. -/
theorem exists_counterDiag4_nontrivial_witness :
    ∃ (A B C D : Matrix (Fin 2) (Fin 2) ℚ),
      A ≠ 0 ∧ D ≠ 0 ∧ ¬ IsUnit A ∧ ¬ IsUnit D ∧
      IsUnit B ∧ IsUnit C ∧
      IsUnit (schurComplementB A B C D) ∧ IsUnit (schurComplementC A B C D) ∧
      schurComplementB A B C D ≠ C ∧ schurComplementC A B C D ≠ B ∧
      IsUnit (fromBlocks A B C D) ∧
      (fromBlocks A B C D)⁻¹ =
        fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
          (schurComplementB A B C D)⁻¹
          (schurComplementC A B C D)⁻¹
          (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 1, 3]
  let C : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 1]
  let D : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
  have hAne : A ≠ 0 := by
    intro h; have := congr_fun (congr_fun h 0) 1; simp [A] at this
  have hDne : D ≠ 0 := by
    intro h; have := congr_fun (congr_fun h 1) 0; simp [D] at this
  have hAnu : ¬ IsUnit A := by
    rw [isUnit_iff_isUnit_det]; simp [A, Matrix.det_fin_two]
  have hDnu : ¬ IsUnit D := by
    rw [isUnit_iff_isUnit_det]; simp [D, Matrix.det_fin_two]
  have hBu : IsUnit B := by
    rw [isUnit_iff_isUnit_det]; norm_num [B, Matrix.det_fin_two]
  have hCu : IsUnit C := by
    rw [isUnit_iff_isUnit_det]; norm_num [C, Matrix.det_fin_two]
  have hBinv : B⁻¹ = !![3, -2; -1, 1] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply]
  have hCinv : C⁻¹ = !![1, -1; -1, 2] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply]
  have hSBval : schurComplementB A B C D = !![2, 1; 1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [schurComplementB, A, C, D, hBinv, Matrix.mul_apply]
  have hSCval : schurComplementC A B C D = !![-1, 2; 1, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [schurComplementC, A, B, D, hCinv, Matrix.mul_apply]
  have hSBu : IsUnit (schurComplementB A B C D) := by
    rw [hSBval, isUnit_iff_isUnit_det]; norm_num [Matrix.det_fin_two]
  have hSCu : IsUnit (schurComplementC A B C D) := by
    rw [hSCval, isUnit_iff_isUnit_det]; norm_num [Matrix.det_fin_two]
  have hSBne : schurComplementB A B C D ≠ C := by
    intro h; have := congr_fun (congr_fun h 1) 1
    rw [hSBval] at this; norm_num [C] at this
  have hSCne : schurComplementC A B C D ≠ B := by
    intro h; have := congr_fun (congr_fun h 0) 0
    rw [hSCval] at this; norm_num [B] at this
  exact ⟨A, B, C, D, hAne, hDne, hAnu, hDnu, hBu, hCu, hSBu, hSCu, hSBne, hSCne,
    isUnit_fromBlocks_by_b hBu hSBu, inv_fromBlocks_by_bc hBu hCu hSBu hSCu⟩

/-- Heterogeneous (`Fin 2` vs `Fin 3`, unequal block sizes) counter-diagonal `5 × 5` witness over
`ℚ` exhibiting the bilateral inverse equations `X * Y = 1` and `Y * X = 1`. -/
theorem exists_heteroCounterDiag_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ)
      (C : Matrix (Fin 3) (Fin 3) ℚ) (D : Matrix (Fin 3) (Fin 2) ℚ),
      A ≠ 0 ∧ D ≠ 0 ∧ IsUnit B ∧ IsUnit C ∧
      IsUnit (schurComplementB A B C D) ∧ IsUnit (schurComplementC A B C D) ∧
      fromBlocks A B C D *
        fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
          (schurComplementB A B C D)⁻¹
          (schurComplementC A B C D)⁻¹
          (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) = 1 ∧
      fromBlocks (-((schurComplementB A B C D)⁻¹ * D * B⁻¹))
          (schurComplementB A B C D)⁻¹
          (schurComplementC A B C D)⁻¹
          (-((schurComplementC A B C D)⁻¹ * A * C⁻¹)) *
        fromBlocks A B C D = 1 := by
  let A : Matrix (Fin 2) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
  let C : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; 0, 0, 2]
  let D : Matrix (Fin 3) (Fin 2) ℚ := !![0, 0; 0, 0; 1, 0]
  have hAne : A ≠ 0 := by
    intro h; have := congr_fun (congr_fun h 0) 0; simp [A] at this
  have hDne : D ≠ 0 := by
    intro h; have := congr_fun (congr_fun h 2) 0; simp [D] at this
  have hBu : IsUnit B := by
    rw [isUnit_iff_isUnit_det]; norm_num [B, Matrix.det_fin_two]
  have hCu : IsUnit C := by
    rw [isUnit_iff_isUnit_det]; norm_num [C, Matrix.det_fin_three]
  have hBinv : B⁻¹ = !![1, -1; 0, 1] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply]
  have hCinv : C⁻¹ = !![1, 0, 0; 0, 1, 0; 0, 0, (1 / 2 : ℚ)] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, Fin.sum_univ_three]
  have hSBval : schurComplementB A B C D = !![1, 0, 0; 0, 1, 0; -1, 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [schurComplementB, A, C, D, hBinv, Matrix.mul_apply]
  have hSCval : schurComplementC A B C D = !![1, 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [schurComplementC, A, B, D, hCinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hSBu : IsUnit (schurComplementB A B C D) := by
    rw [hSBval, isUnit_iff_isUnit_det]; norm_num [Matrix.det_fin_three]
  have hSCu : IsUnit (schurComplementC A B C D) := by
    rw [hSCval, isUnit_iff_isUnit_det]; norm_num [Matrix.det_fin_two]
  exact ⟨A, B, C, D, hAne, hDne, hBu, hCu, hSBu, hSCu,
    fromBlocks_mul_invByBC_eq_one hBu hCu hSBu hSCu,
    invByBC_mul_fromBlocks_eq_one hBu hCu hSBu hSCu⟩

/-- Full nontrivial `4 × 4` principal-diagonal witness over `ℚ` where `A`, `D`, `S_A`, and `S_D`
are all units with nonzero off-diagonal couplings, verifying the symmetric combined formula and
Woodbury Schur-complement compatibility. -/
theorem exists_principalDiag4_ad_witness :
    ∃ (A B C D : Matrix (Fin 2) (Fin 2) ℚ),
      B ≠ 0 ∧ C ≠ 0 ∧
      IsUnit A ∧ IsUnit D ∧
      IsUnit (schurComplementA A B C D) ∧ IsUnit (schurComplementD A B C D) ∧
      (fromBlocks A B C D)⁻¹ =
        fromBlocks (schurComplementD A B C D)⁻¹
          (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
          (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
          (schurComplementA A B C D)⁻¹ ∧
      (schurComplementD A B C D)⁻¹ =
        A⁻¹ + A⁻¹ * B * (schurComplementA A B C D)⁻¹ * C * A⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]
  let C : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
  let D : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 2]
  have hBne : B ≠ 0 := by
    intro h; have := congr_fun (congr_fun h 0) 0; simp [B] at this
  have hCne : C ≠ 0 := by
    intro h; have := congr_fun (congr_fun h 0) 0; simp [C] at this
  have hAu : IsUnit A := by
    rw [isUnit_iff_isUnit_det]; norm_num [A, Matrix.det_fin_two]
  have hDu : IsUnit D := by
    rw [isUnit_iff_isUnit_det]; norm_num [D, Matrix.det_fin_two]
  have hAinv : A⁻¹ = !![(1 / 2 : ℚ), (-1 / 2 : ℚ); 0, 1] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply]
  have hSAval : schurComplementA A B C D = !![1, (1 / 2 : ℚ); 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [schurComplementA, A, B, C, D, hAinv, Matrix.mul_apply]
  have hSAu : IsUnit (schurComplementA A B C D) := by
    rw [hSAval, isUnit_iff_isUnit_det]; norm_num [Matrix.det_fin_two]
  have hSDu : IsUnit (schurComplementD A B C D) :=
    (isUnit_schurComplementA_iff_schurComplementD A B C D hAu hDu).mp hSAu
  exact ⟨A, B, C, D, hBne, hCne, hAu, hDu, hSAu, hSDu,
    inv_fromBlocks_by_ad hAu hDu hSAu hSDu, inv_schurComplementD_eq hAu hDu hSAu⟩

end Witnesses

end Papers.arxiv_2305_11103
