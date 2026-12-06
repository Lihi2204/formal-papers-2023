module

/-
Source paper attribution (adapted work):
- Authors: Maouche Youcef
- Title: Linear codes with arbitrary dimensional hull and pure LCD code
- Source: arXiv:2306.00285 (v1), https://arxiv.org/abs/2306.00285v1
- Copyright: Copyright © 2023 Maouche Youcef. Retained under the license below.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 legalcode).
- Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
  mathematical content of the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original author(s) or
  attribution parties.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import Papers.arxiv_2306_00285.MatrixMinors

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pure LCD Codes and One-Dimensional Hull Constructions (`arXiv:2306.00285v1`, Section 4.1–4.6)

This module formalizes Section 4.1–4.6 (lines 299–355) of Maouche Youcef's preprint *Linear codes
with arbitrary dimensional hull and pure LCD code* (`arXiv:2306.00285v1`):

* **Definition 4.1 & Remark 4.2** (lines 302–309): pure LCD characterizations via hull dimension
  (`not_isPureLCD_iff_exists_unitDiagScale_not_isLCD`) and scaled Gram determinants, plus
  invariance for finite fields of size `2` or `3`
  (`hullDim_eq_of_isMonomialEquivalent_of_card_le_three`,
  `isPureLCD_iff_isLCD_of_card_le_three`).
* **Example 4.3** (lines 313–320): the `[6, 3]` pure LCD code `example43Code` over `ZMod 5`.
* **Standard-form `[I_k | P]` Gram perturbation setup & Theorem 4.4 (lines 325–339)**:
  constructing a monomially equivalent code with `1`-dimensional hull when
  `-det(M)/det(M_{\{i\}}) + 1` is a nonzero square (with witness `theorem44_witness_zmod_five`).
* **Lemma 4.6 (lines 347–354)**: characteristic-`2` diagonal determinant
  vanishing criterion `det(M + diag(u)) = 0` (`u i ≠ 1`) for non-pure LCD codes.

## Formalization Notes

* In Theorem 4.4 (`main.tex:328`), writing $-\det(M)/\det(M_{\{i\}}) + 1$ implicitly requires
  `(principalDelete M {i}).det ≠ 0`, which is stated explicitly.
* In Lemma 4.6 (`main.tex:349`), $\mathbf{u} \in \mathbb{F}_q^n$ corresponds to
  $\mathbf{u} \in \mathbb{F}_q^k$ (`u : κ → F`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00285

open scoped Matrix

/-! ### 1. Definition 4.1 (Pure LCD code) and Remark 4.2 -/

section Definition41AndRemark42

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]

/-- **Definition 4.1** (lines 302–305 of `arXiv:2306.00285v1`): a linear code `C` over a field `F`
is pure LCD if and only if every monomially equivalent code `C'` has hull dimension `0`. -/
theorem isPureLCD_iff_forall_isMonomialEquivalent_hullDim_eq_zero
    (C : TauCeti.LinearCode F ι) :
    C.IsPureLCD ↔
      ∀ C' : TauCeti.LinearCode F ι, TauCeti.IsMonomialEquivalent C C' → C'.hullDim = 0 := by
  rw [Submodule.isPureLCD_iff_forall_isMonomialEquivalent]
  exact forall_congr' fun C' ↦ imp_congr_right fun _ ↦ Submodule.isLCD_iff_hullDim_eq_zero C'

/-- A linear code `C` is not pure LCD if and only if some unit diagonal scaling `C.unitDiagScale a`
is not LCD. -/
theorem not_isPureLCD_iff_exists_unitDiagScale_not_isLCD
    (C : TauCeti.LinearCode F ι) :
    ¬ C.IsPureLCD ↔ ∃ a : ι → Fˣ, ¬ (C.unitDiagScale a).IsLCD := by
  rw [Submodule.isPureLCD_def, not_forall]

/-- Over a field, a linear code `C` is not pure LCD if and only if some unit diagonal scaling
`C.unitDiagScale a` has positive hull dimension. -/
theorem not_isPureLCD_iff_exists_unitDiagScale_hullDim_pos
    (C : TauCeti.LinearCode F ι) :
    ¬ C.IsPureLCD ↔ ∃ a : ι → Fˣ, 0 < (C.unitDiagScale a).hullDim := by
  rw [Submodule.isPureLCD_iff_forall_hullDim_eq_zero, not_forall]
  exact exists_congr fun a ↦ Nat.pos_iff_ne_zero.symm

/-- For a matrix `G : Matrix κ ι F` with linearly independent rows, the generated code
`G.generatedBy` is pure LCD if and only if the scaled Gram matrix
`(G * Matrix.diagonal a) * (G * Matrix.diagonal a)ᵀ` has nonzero determinant for every unit scaling
`a : ι → Fˣ`. -/
theorem generatedBy_isPureLCD_iff_forall_det_mul_transpose_ne_zero [DecidableEq ι] [DecidableEq κ]
    {G : Matrix κ ι F} (hli : LinearIndependent F G.row) :
    G.generatedBy.IsPureLCD ↔
      ∀ a : ι → Fˣ,
        ((G * Matrix.diagonal fun j ↦ (a j : F)) *
          (G * Matrix.diagonal fun j ↦ (a j : F))ᵀ).det ≠ 0 := by
  rw [Submodule.isPureLCD_def]
  refine forall_congr' fun a ↦ ?_
  rw [← Matrix.generatedBy_mul_diagonal_units,
    Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero
      ((Matrix.linearIndependent_row_mul_diagonal_units_iff G a).mpr hli)]

/-- Given a full-row-rank generator matrix `G` for `C`, `C` is pure LCD if and only if
`det ((G * diag(a)) (G * diag(a))ᵀ) ≠ 0` for every `a : ι → Fˣ`. -/
theorem isPureLCD_iff_forall_det_mul_transpose_ne_zero [DecidableEq ι] [DecidableEq κ]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.IsPureLCD ↔
      ∀ a : ι → Fˣ,
        ((G * Matrix.diagonal fun j ↦ (a j : F)) *
          (G * Matrix.diagonal fun j ↦ (a j : F))ᵀ).det ≠ 0 := by
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
    generatedBy_isPureLCD_iff_forall_det_mul_transpose_ne_zero hli]

/-- In any finite field `F` of cardinality at most `3`, every unit squares to `1`. -/
private lemma units_sq_eq_one_of_card_le_three [Fintype F] (hcard : Fintype.card F ≤ 3)
    (u : Fˣ) : (u : F) ^ 2 = 1 := by
  classical
  have hu_card : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units (α := F)
  have hpos : 0 < Fintype.card Fˣ := Fintype.card_pos
  have hpow : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
  have hu2 : u ^ 2 = 1 := by
    rcases (show Fintype.card Fˣ = 1 ∨ Fintype.card Fˣ = 2 by omega) with h | h
    · rw [h, pow_one] at hpow
      rw [hpow, one_pow]
    · rwa [h] at hpow
  exact congrArg Units.val hu2

/-- **Remark 4.2 (hull invariance for `q ≤ 3`)** (lines 307–309 of `arXiv:2306.00285v1`): over any
finite field `F` with `Fintype.card F ≤ 3` (i.e. `q = 2` or `q = 3`), monomially equivalent linear
codes have the same hull dimension. -/
theorem hullDim_eq_of_isMonomialEquivalent_of_card_le_three [Fintype F]
    (hcard : Fintype.card F ≤ 3)
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (hCD : TauCeti.IsMonomialEquivalent C D) :
    C.hullDim = D.hullDim :=
  Submodule.hullDim_eq_of_isMonomialEquivalent_of_forall_units_sq_eq_one
    (units_sq_eq_one_of_card_le_three hcard) hCD

/-- **Remark 4.2 (pure LCD equivalence for `q ≤ 3`)** (lines 307–309 of `arXiv:2306.00285v1`):
over any finite field `F` with `Fintype.card F ≤ 3` (i.e. `q = 2` or `q = 3`), a linear code is
pure LCD if and only if it is LCD. -/
theorem isPureLCD_iff_isLCD_of_card_le_three [Fintype F]
    (hcard : Fintype.card F ≤ 3) (C : TauCeti.LinearCode F ι) :
    C.IsPureLCD ↔ C.IsLCD :=
  Submodule.isPureLCD_iff_isLCD_of_forall_units_sq_eq_one
    (units_sq_eq_one_of_card_le_three hcard) C

/-- **Remark 4.2 (hull invariance for `q ∈ {2, 3}`)** (lines 307–309 of `arXiv:2306.00285v1`):
over any finite field `F` with `Fintype.card F = 2 ∨ Fintype.card F = 3`, monomially equivalent
linear codes have the same hull dimension. -/
theorem hullDim_eq_of_isMonomialEquivalent_of_card_eq_two_or_three [Fintype F]
    (hcard : Fintype.card F = 2 ∨ Fintype.card F = 3)
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (hCD : TauCeti.IsMonomialEquivalent C D) :
    C.hullDim = D.hullDim :=
  hullDim_eq_of_isMonomialEquivalent_of_card_le_three (by omega) hCD

/-- **Remark 4.2 (pure LCD equivalence for `q ∈ {2, 3}`)** (lines 307–309 of `arXiv:2306.00285v1`):
over any finite field `F` with `Fintype.card F = 2 ∨ Fintype.card F = 3`, a linear code is pure LCD
if and only if it is LCD. -/
theorem isPureLCD_iff_isLCD_of_card_eq_two_or_three [Fintype F]
    (hcard : Fintype.card F = 2 ∨ Fintype.card F = 3) (C : TauCeti.LinearCode F ι) :
    C.IsPureLCD ↔ C.IsLCD :=
  isPureLCD_iff_isLCD_of_card_le_three (by omega) C

end Definition41AndRemark42

/-! ### 2. Example 4.3: Concrete `[6, 3]` pure LCD code over `ZMod 5` -/

section Example43

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Generator matrix `G` of the `[6, 3]` linear code over `ZMod 5` in Example 4.3
(lines 314–318 of `arXiv:2306.00285v1`). -/
def example43G : Matrix (Fin 3) (Fin 6) (ZMod 5) :=
  ![![1, 0, 0, 0, 0, 4],
    ![0, 1, 0, 2, 4, 0],
    ![0, 0, 1, 0, 0, 3]]

/-- The rows of `example43G` are linearly independent over `ZMod 5`. -/
theorem linearIndependent_rows_example43G :
    LinearIndependent (ZMod 5) example43G.row := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have hi := congrFun hf (Fin.castAdd 3 i)
  dsimp [Matrix.row] at hi
  fin_cases i <;> simpa [example43G, Fin.sum_univ_three] using hi

/-- The matrix `example43G` has rank `3` over `ZMod 5`. -/
theorem rank_example43G :
    example43G.rank = 3 := by
  rw [← Matrix.finrank_generatedBy,
    ← TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy example43G) linearIndependent_rows_example43G,
    Fintype.card_fin]

/-- In `ZMod 5`, the square of every nonzero element is either `1` or `4`. -/
private lemma zmod5_sq_eq_one_or_four {x : ZMod 5} (hx : x ≠ 0) :
    x ^ 2 = 1 ∨ x ^ 2 = 4 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · left; rfl
  · right; rfl
  · right; rfl
  · left; rfl

/-- First Gram determinant factor `(u 1 ^ 2 + 4 * u 3 ^ 2 + u 4 ^ 2)` is nonzero in `ZMod 5`
whenever `u 1 ^ 2, u 3 ^ 2, u 4 ^ 2 ∈ {1, 4}`. -/
private lemma zmod5_factor1_ne_zero {a b c : ZMod 5}
    (ha : a = 1 ∨ a = 4) (hb : b = 1 ∨ b = 4) (hc : c = 1 ∨ c = 4) :
    a + 4 * b + c ≠ 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

/-- Second Gram determinant factor `(u 0 ^ 2 * u 2 ^ 2 + 4 * u 0 ^ 2 * u 5 ^ 2 + u 2 ^ 2 * u 5 ^ 2)`
is nonzero in `ZMod 5` whenever `u 0 ^ 2, u 2 ^ 2, u 5 ^ 2 ∈ {1, 4}`. -/
private lemma zmod5_factor2_ne_zero {a b c : ZMod 5}
    (ha : a = 1 ∨ a = 4) (hb : b = 1 ∨ b = 4) (hc : c = 1 ∨ c = 4) :
    a * b + 4 * a * c + b * c ≠ 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

private lemma entry_example43_gram (u : Fin 6 → ZMod 5) (r s : Fin 3) :
    ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) r s =
      ∑ j : Fin 6, (example43G r j * u j) * (example43G s j * u j) := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]

/-- Explicit factorization of the scaled Gram determinant of `example43G` over `ZMod 5`. -/
private lemma det_example43_gram_eq (u : Fin 6 → ZMod 5) :
    ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ).det =
      (u 1 ^ 2 + 4 * u 3 ^ 2 + u 4 ^ 2) *
        (u 0 ^ 2 * u 2 ^ 2 + 4 * u 0 ^ 2 * u 5 ^ 2 + u 2 ^ 2 * u 5 ^ 2) := by
  have h16 : (16 : ZMod 5) = 1 := by decide
  have h12 : (12 : ZMod 5) = 2 := by decide
  have h9 : (9 : ZMod 5) = 4 := by decide
  have h00 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 0 0 =
      u 0 ^ 2 + u 5 ^ 2 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]; ring_nf; rw [h16]; ring
  have h01 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 0 1 = 0 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]
  have h02 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 0 2 =
      2 * u 5 ^ 2 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]; ring_nf; rw [h12]
  have h10 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 1 0 = 0 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]
  have h11 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 1 1 =
      u 1 ^ 2 + 4 * u 3 ^ 2 + u 4 ^ 2 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]; ring_nf; rw [h16]; ring
  have h12' : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 1 2 = 0 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]
  have h20 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 2 0 =
      2 * u 5 ^ 2 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]; ring_nf; rw [h12]
  have h21 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 2 1 = 0 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]
  have h22 : ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ) 2 2 =
      u 2 ^ 2 + 4 * u 5 ^ 2 := by
    rw [entry_example43_gram]; simp [Fin.sum_univ_six, example43G]; ring_nf; rw [h9]
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12', h20, h21, h22]
  ring

/-- For every nonzero diagonal scaling `u : Fin 6 → ZMod 5`, the scaled Gram matrix
`(example43G * diag(u)) (example43G * diag(u))ᵀ` has nonzero determinant over `ZMod 5`. -/
theorem det_example43_gram_ne_zero (u : Fin 6 → ZMod 5) (hu : ∀ j, u j ≠ 0) :
    ((example43G * Matrix.diagonal u) * (example43G * Matrix.diagonal u)ᵀ).det ≠ 0 := by
  rw [det_example43_gram_eq]
  exact mul_ne_zero
    (zmod5_factor1_ne_zero
      (zmod5_sq_eq_one_or_four (hu 1))
      (zmod5_sq_eq_one_or_four (hu 3))
      (zmod5_sq_eq_one_or_four (hu 4)))
    (zmod5_factor2_ne_zero
      (zmod5_sq_eq_one_or_four (hu 0))
      (zmod5_sq_eq_one_or_four (hu 2))
      (zmod5_sq_eq_one_or_four (hu 5)))

/-- **Example 4.3** (lines 313–320 of `arXiv:2306.00285v1`): the `[6, 3]` linear code over
`ZMod 5` generated by the rows of `example43G`. -/
def example43Code : TauCeti.LinearCode (ZMod 5) (Fin 6) :=
  example43G.generatedBy

/-- Definitional unfolding of `Papers.arxiv_2306_00285.example43Code`. -/
theorem example43Code_def :
    example43Code = example43G.generatedBy := by
  rfl

/-- `example43G` is a generator matrix of `example43Code`. -/
theorem isGeneratorMatrix_example43Code :
    example43Code.IsGeneratorMatrix example43G :=
  Matrix.isGeneratorMatrix_generatedBy example43G

/-- The code `example43Code` has dimension `3` over `ZMod 5`. -/
@[simp]
theorem finrank_example43Code :
    Module.finrank (ZMod 5) example43Code = 3 := by
  rw [example43Code_def, Matrix.finrank_generatedBy, rank_example43G]

/-- **Example 4.3 main claim** (lines 319–320 of `arXiv:2306.00285v1`): `example43Code` is a pure
LCD code over `ZMod 5`, verified unconditionally in Lean via `det_example43_gram_ne_zero`. -/
theorem isPureLCD_example43Code :
    example43Code.IsPureLCD := by
  rw [example43Code_def,
    generatedBy_isPureLCD_iff_forall_det_mul_transpose_ne_zero
      linearIndependent_rows_example43G]
  intro a
  exact det_example43_gram_ne_zero
    (fun j ↦ (a j : ZMod 5)) (fun j ↦ (a j).ne_zero)

/-- In particular, `example43Code` is LCD. -/
theorem isLCD_example43Code :
    example43Code.IsLCD :=
  isPureLCD_example43Code.isLCD

/-- Every linear code monomially equivalent to `example43Code` is LCD. -/
theorem isLCD_of_isMonomialEquivalent_example43Code
    (C' : TauCeti.LinearCode (ZMod 5) (Fin 6))
    (hC' : TauCeti.IsMonomialEquivalent example43Code C') :
    C'.IsLCD :=
  Submodule.isPureLCD_iff_forall_isMonomialEquivalent.mp isPureLCD_example43Code C' hC'

/-- Every linear code monomially equivalent to `example43Code` has hull dimension `0`. -/
theorem hullDim_eq_zero_of_isMonomialEquivalent_example43Code
    (C' : TauCeti.LinearCode (ZMod 5) (Fin 6))
    (hC' : TauCeti.IsMonomialEquivalent example43Code C') :
    C'.hullDim = 0 :=
  (isLCD_of_isMonomialEquivalent_example43Code C' hC').hullDim_eq_zero

end Example43

/-! ### 3. Standard-form generator matrix `[I_k | P]` and Gram perturbation setup -/

section StandardFormSetup

variable {F R κ ν : Type*}

/-- A standard-form generator matrix `G = [I_k | P]` (`Matrix.fromCols (1 : Matrix κ κ F) P`)
generates a linear code of dimension `Fintype.card κ`. -/
theorem finrank_generatedBy_one_fromCols [Field F] [Fintype κ] [DecidableEq κ]
    (P : Matrix κ ν F) :
    Module.finrank F (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy = Fintype.card κ :=
  (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy _)
    (Matrix.linearIndependent_row_one_fromCols P)).symm

/-- The Gram matrix `G * Gᵀ` of a standard-form matrix `G = [I_k | P]` equals `1 + P * Pᵀ`. -/
theorem one_fromCols_mul_transpose [CommSemiring R] [Fintype κ] [Fintype ν] [DecidableEq κ]
    (P : Matrix κ ν R) :
    (Matrix.fromCols (1 : Matrix κ κ R) P) * (Matrix.fromCols (1 : Matrix κ κ R) P)ᵀ =
      1 + P * Pᵀ := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_one,
    Matrix.mul_one]

/-- Right-multiplying `G = [I_k | P]` by `Matrix.diagonal (Sum.elim v 1)` scales the left identity
block to `Matrix.diagonal v` and leaves the right block `P` unchanged. -/
theorem one_fromCols_mul_diagonal_sumElim_one [CommSemiring R] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (P : Matrix κ ν R) (v : κ → R) :
    (Matrix.fromCols (1 : Matrix κ κ R) P) * Matrix.diagonal (Sum.elim v (1 : ν → R)) =
      Matrix.fromCols (Matrix.diagonal v) P := by
  ext i (j | j)
  · by_cases hij : i = j <;> simp [hij, Matrix.mul_diagonal]
  · simp [Matrix.mul_diagonal]

/-- **Standard-form Gram perturbation identity**: for `G = [I_k | P]` and any vector `v : κ → R`
scaling the first `κ` coordinates and `1` on the remaining `ν` coordinates, the scaled Gram matrix
is `G * Gᵀ + Matrix.diagonal (fun i ↦ v i ^ 2 - 1)`. -/
theorem one_fromCols_mul_diagonal_sumElim_one_mul_transpose [CommRing R] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (P : Matrix κ ν R) (v : κ → R) :
    ((Matrix.fromCols (1 : Matrix κ κ R) P) * Matrix.diagonal (Sum.elim v (1 : ν → R))) *
        ((Matrix.fromCols (1 : Matrix κ κ R) P) * Matrix.diagonal (Sum.elim v (1 : ν → R)))ᵀ =
      (Matrix.fromCols (1 : Matrix κ κ R) P) * (Matrix.fromCols (1 : Matrix κ κ R) P)ᵀ +
        Matrix.diagonal (fun i ↦ v i ^ 2 - 1) := by
  rw [one_fromCols_mul_diagonal_sumElim_one P v, one_fromCols_mul_transpose,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [sq]
    ring
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

/-- Single-coordinate specialization of `one_fromCols_mul_diagonal_sumElim_one_mul_transpose`:
scaling only column `Sum.inl i` of `G = [I_k | P]` by `c` perturbs `G * Gᵀ` by the rank-1 diagonal
matrix `Matrix.diagonal (Pi.single i (c ^ 2 - 1))`. -/
theorem one_fromCols_mul_diagonal_update_one_mul_transpose [CommRing R] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (P : Matrix κ ν R) (i : κ) (c : R) :
    ((Matrix.fromCols (1 : Matrix κ κ R) P) *
        Matrix.diagonal (Sum.elim (Function.update (1 : κ → R) i c) (1 : ν → R))) *
      ((Matrix.fromCols (1 : Matrix κ κ R) P) *
        Matrix.diagonal (Sum.elim (Function.update (1 : κ → R) i c) (1 : ν → R)))ᵀ =
      (Matrix.fromCols (1 : Matrix κ κ R) P) * (Matrix.fromCols (1 : Matrix κ κ R) P)ᵀ +
        Matrix.diagonal (Pi.single i (c ^ 2 - 1)) := by
  rw [one_fromCols_mul_diagonal_sumElim_one_mul_transpose P]
  congr 2
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- For a code `C` with standard-form generator matrix `G = [I_k | P]` and `M = G * Gᵀ`, the
unit-scaled code `C.unitDiagScale (Sum.elim u 1)` (`u : κ → Fˣ`) is LCD if and only if
`(M + Matrix.diagonal (fun i ↦ (u i : F) ^ 2 - 1)).det ≠ 0`. -/
theorem isLCD_unitDiagScale_sumElim_one_iff_det_add_diagonal_ne_zero
    [Field F] [Fintype κ] [Fintype ν] [DecidableEq κ]
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P)) (u : κ → Fˣ) :
    (C.unitDiagScale (Sum.elim u (1 : ν → Fˣ))).IsLCD ↔
      ((Matrix.fromCols (1 : Matrix κ κ F) P) * (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ +
        Matrix.diagonal (fun i ↦ (u i : F) ^ 2 - 1)).det ≠ 0 := by
  classical
  have hsum :
      (fun j : κ ⊕ ν ↦ ((Sum.elim u (1 : ν → Fˣ) j : Fˣ) : F)) =
        Sum.elim (fun i : κ ↦ (u i : F)) (1 : ν → F) := by
    ext (i | j) <;> rfl
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C _).mp hG,
    ← Matrix.generatedBy_mul_diagonal_units,
    Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero
      ((Matrix.linearIndependent_row_mul_diagonal_units_iff _ _).mpr
        (Matrix.linearIndependent_row_one_fromCols P)),
    hsum, one_fromCols_mul_diagonal_sumElim_one_mul_transpose P]

end StandardFormSetup

/-! ### 4. Theorem 4.4: 1-dimensional hull construction via single minor -/

section Theorem44

variable {F κ ν : Type*} [Field F] [Fintype κ] [Fintype ν] [DecidableEq κ]

/-- Algebraic core of Theorem 4.4 (line 334 of `arXiv:2306.00285v1`): if
`(principalDelete M {i}).det ≠ 0` and `a ^ 2 = -M.det / (principalDelete M {i}).det + 1`, then
`(M + Matrix.diagonal (Pi.single i (a ^ 2 - 1))).det = 0`. -/
theorem det_add_diagonal_single_eq_zero_of_sq_eq
    (M : Matrix κ κ F) {i : κ} (hMi : (principalDelete M {i}).det ≠ 0)
    {a : F} (ha : a ^ 2 = -M.det / (principalDelete M {i}).det + 1) :
    (M + Matrix.diagonal (Pi.single i (a ^ 2 - 1))).det = 0 := by
  rw [det_add_diagonal_single, ha, add_sub_cancel_right, div_mul_cancel₀ _ hMi,
    add_neg_cancel]

/-- **Theorem 4.4 (1-dimensional hull construction)** (lines 325–338 of
`arXiv:2306.00285v1`): let `C` be an LCD code with standard-form generator matrix
`G = [I_k | P]` and Gram matrix `M = G * Gᵀ`. If `(principalDelete M {i}).det ≠ 0` and
`α : Fˣ` satisfies `(α : F) ^ 2 = -M.det / (principalDelete M {i}).det + 1`, then scaling the
`i`-th systematic coordinate by `α` yields a code with `1`-dimensional Euclidean hull. -/
theorem hullDim_unitDiagScale_update_eq_one_of_sq_eq
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P))
    (hLCD : C.IsLCD) {i : κ}
    (hMi :
      (principalDelete
        ((Matrix.fromCols (1 : Matrix κ κ F) P) *
          (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det ≠ 0)
    {α : Fˣ}
    (hα :
      (α : F) ^ 2 =
        -((Matrix.fromCols (1 : Matrix κ κ F) P) *
            (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ).det /
          (principalDelete
            ((Matrix.fromCols (1 : Matrix κ κ F) P) *
              (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det + 1) :
    (C.unitDiagScale (Sum.elim (Function.update (1 : κ → Fˣ) i α) (1 : ν → Fˣ))).hullDim = 1 := by
  classical
  let G := Matrix.fromCols (1 : Matrix κ κ F) P
  let M := G * Gᵀ
  have hli : LinearIndependent F G.row := Matrix.linearIndependent_row_one_fromCols P
  have hM : M.det ≠ 0 :=
    (TauCeti.LinearCode.isLCD_iff_det_mul_transpose_ne_zero hG hli).mp hLCD
  let a : κ ⊕ ν → Fˣ := Sum.elim (Function.update (1 : κ → Fˣ) i α) (1 : ν → Fˣ)
  have ha_coe :
      (fun j : κ ⊕ ν ↦ (a j : F)) =
        Sum.elim (Function.update (1 : κ → F) i (α : F)) (1 : ν → F) := by
    ext (j | j)
    · by_cases hj : j = i
      · subst hj
        simp [a]
      · simp [a, hj]
    · rfl
  have hli_a : LinearIndependent F (G * Matrix.diagonal fun j ↦ (a j : F)).row :=
    (Matrix.linearIndependent_row_mul_diagonal_units_iff G a).mpr hli
  have hrank_add := Matrix.rank_mul_transpose_add_hullDim_generatedBy hli_a
  rw [Matrix.generatedBy_mul_diagonal_units, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
    ha_coe, one_fromCols_mul_diagonal_update_one_mul_transpose P i (α : F)] at hrank_add
  have hdet0 : (M + Matrix.diagonal (Pi.single i ((α : F) ^ 2 - 1))).det = 0 :=
    det_add_diagonal_single_eq_zero_of_sq_eq M hMi hα
  have hdrop : Fintype.card κ - (M + Matrix.diagonal (Pi.single i ((α : F) ^ 2 - 1))).rank = 1 :=
    card_sub_rank_add_diagonal_single_eq_one hM hdet0
  have hrank_add' :
      (M + Matrix.diagonal (Pi.single i ((α : F) ^ 2 - 1))).rank +
        (C.unitDiagScale (Sum.elim (Function.update (1 : κ → Fˣ) i α) (1 : ν → Fˣ))).hullDim =
      Fintype.card κ := hrank_add
  omega

/-- **Theorem 4.4 (non-pure LCD conclusion)** (lines 325–329 of
`arXiv:2306.00285v1`): under the hypotheses of Theorem 4.4, `C` is not a pure LCD code. -/
theorem not_isPureLCD_of_sq_eq_neg_det_div_principalDelete_add_one
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P))
    (hLCD : C.IsLCD) {i : κ}
    (hMi :
      (principalDelete
        ((Matrix.fromCols (1 : Matrix κ κ F) P) *
          (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det ≠ 0)
    {α : Fˣ}
    (hα :
      (α : F) ^ 2 =
        -((Matrix.fromCols (1 : Matrix κ κ F) P) *
            (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ).det /
          (principalDelete
            ((Matrix.fromCols (1 : Matrix κ κ F) P) *
              (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det + 1) :
    ¬ C.IsPureLCD := by
  rw [Submodule.isPureLCD_iff_forall_hullDim_eq_zero]
  intro h
  have h1 := hullDim_unitDiagScale_update_eq_one_of_sq_eq hG hLCD hMi hα
  have h0 := h (Sum.elim (Function.update 1 i α) 1)
  omega

/-- **Theorem 4.4 (combined form)** (lines 325–329 of `arXiv:2306.00285v1`): if
there exists `i : κ` with `(principalDelete M {i}).det ≠ 0` such that
`-M.det / (principalDelete M {i}).det + 1` is a nonzero square in `F`, then `C` is not pure LCD
and admits a unit diagonal scaling (updating only coordinate `Sum.inl i`) with hull dimension
`1`. -/
theorem theorem44_not_isPureLCD_and_exists_hullDim_eq_one
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P))
    (hLCD : C.IsLCD)
    (h :
      ∃ (i : κ) (α : Fˣ),
        (principalDelete
          ((Matrix.fromCols (1 : Matrix κ κ F) P) *
            (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det ≠ 0 ∧
        (α : F) ^ 2 =
          -((Matrix.fromCols (1 : Matrix κ κ F) P) *
              (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ).det /
            (principalDelete
              ((Matrix.fromCols (1 : Matrix κ κ F) P) *
                (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det + 1) :
    ¬ C.IsPureLCD ∧ ∃ a : κ ⊕ ν → Fˣ, (C.unitDiagScale a).hullDim = 1 := by
  rcases h with ⟨i, α, hMi, hα⟩
  exact ⟨not_isPureLCD_of_sq_eq_neg_det_div_principalDelete_add_one hG hLCD hMi hα,
    Sum.elim (Function.update 1 i α) 1,
    hullDim_unitDiagScale_update_eq_one_of_sq_eq hG hLCD hMi hα⟩

/-- **Theorem 4.4 (`IsSquare` formulation)** (lines 325–329 of
`arXiv:2306.00285v1`): literal formulation using `IsSquare (-det(M)/det(M_{\{i\}}) + 1)` and
nonvanishing `-det(M)/det(M_{\{i\}}) + 1 ≠ 0`. -/
theorem theorem44_of_isSquare
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P))
    (hLCD : C.IsLCD)
    (h :
      ∃ i : κ,
        (principalDelete
          ((Matrix.fromCols (1 : Matrix κ κ F) P) *
            (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det ≠ 0 ∧
        IsSquare
          (-((Matrix.fromCols (1 : Matrix κ κ F) P) *
              (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ).det /
            (principalDelete
              ((Matrix.fromCols (1 : Matrix κ κ F) P) *
                (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det + 1) ∧
        -((Matrix.fromCols (1 : Matrix κ κ F) P) *
            (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ).det /
          (principalDelete
            ((Matrix.fromCols (1 : Matrix κ κ F) P) *
              (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ) {i}).det + 1 ≠ 0) :
    ¬ C.IsPureLCD ∧ ∃ a : κ ⊕ ν → Fˣ, (C.unitDiagScale a).hullDim = 1 := by
  rcases h with ⟨i, hMi, ⟨α, hαsq⟩, hne0⟩
  have hα0 : α ≠ 0 := by
    intro h0
    apply hne0
    rw [hαsq, h0, zero_mul]
  refine theorem44_not_isPureLCD_and_exists_hullDim_eq_one hG hLCD
    ⟨i, Units.mk0 α hα0, hMi, ?_⟩
  simp only [Units.val_mk0, sq]
  exact hαsq.symm

end Theorem44

section Theorem44Witness

local instance instFactPrimeFiveWitness : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity witness for Theorem 4.4: the `[2, 1]` code over `ZMod 5` with standard-form
generator matrix `G = [1 | 1]` is LCD, satisfies the nonzero-square condition at `i = 0` with
`α = 2`, is not pure LCD, and attains hull dimension `1` under scaling coordinate `Sum.inl 0` by
`2`. -/
theorem theorem44_witness_zmod_five :
    let P : Matrix (Fin 1) (Fin 1) (ZMod 5) := 1
    let G := Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 5)) P
    let C := G.generatedBy
    let α : (ZMod 5)ˣ := Units.mk0 2 (by decide)
    C.IsLCD ∧ ¬ C.IsPureLCD ∧
      (C.unitDiagScale (Sum.elim (Function.update 1 0 α) 1)).hullDim = 1 := by
  intro P G C α
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hM_eq : G * Gᵀ = (2 : Matrix (Fin 1) (Fin 1) (ZMod 5)) := by
    dsimp [G, P]
    rw [one_fromCols_mul_transpose, Matrix.transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    decide
  have hM_det : (G * Gᵀ).det = 2 := by
    rw [hM_eq, Matrix.det_fin_one]
    decide
  have hLCD : C.IsLCD := by
    rw [TauCeti.LinearCode.isLCD_iff_det_mul_transpose_ne_zero hG
      (Matrix.linearIndependent_row_one_fromCols P), hM_det]
    decide
  have hMi : (principalDelete (G * Gᵀ) ({0} : Finset (Fin 1))).det ≠ 0 := by
    have huniv : ({0} : Finset (Fin 1)) = Finset.univ := by decide
    rw [huniv, det_principalDelete_univ]
    exact one_ne_zero
  have hα :
      (α : ZMod 5) ^ 2 =
        -(G * Gᵀ).det / (principalDelete (G * Gᵀ) ({0} : Finset (Fin 1))).det + 1 := by
    have huniv : ({0} : Finset (Fin 1)) = Finset.univ := by decide
    rw [huniv, det_principalDelete_univ, hM_det, div_one]
    simp only [α, Units.val_mk0]
    decide
  exact ⟨hLCD,
    not_isPureLCD_of_sq_eq_neg_det_div_principalDelete_add_one hG hLCD hMi hα,
    hullDim_unitDiagScale_update_eq_one_of_sq_eq hG hLCD hMi hα⟩

end Theorem44Witness

/-! ### 5. Lemma 4.6: Even-characteristic determinant vanishing criterion -/

section Lemma46

variable {F κ ν : Type*} [Field F] [CharP F 2]

/-- In characteristic `2`, every element of a finite field `F` is a square. -/
private lemma exists_sq_eq_char_two [Finite F] (z : F) :
    ∃ x : F, x ^ 2 = z :=
  Finite.injective_iff_surjective.mp (RingHom.injective (frobenius F 2)) z

/-- In a finite field `F` of characteristic `2`, every element `y : F` with `y ≠ 1` can be written
as `(a : F) ^ 2 - 1` for some unit `a : Fˣ`. -/
theorem exists_unit_sq_sub_one_eq_of_ne_one_char_two [Finite F] {y : F} (hy : y ≠ 1) :
    ∃ a : Fˣ, (a : F) ^ 2 - 1 = y := by
  obtain ⟨x, hx⟩ := exists_sq_eq_char_two (y + 1)
  have hy1 : y + 1 ≠ 0 := by
    intro h
    apply hy
    calc y = (y + 1) - 1 := by ring
      _ = 0 - 1 := by rw [h]
      _ = 1 := by rw [zero_sub, CharTwo.neg_eq]
  have hx0 : x ≠ 0 := by
    intro h
    apply hy1
    rw [← hx, h, sq, mul_zero]
  refine ⟨Units.mk0 x hx0, ?_⟩
  simp only [Units.val_mk0]
  rw [hx, add_sub_cancel_right]

/-- In characteristic `2`, `(a : F) ^ 2 - 1 ≠ 1` for every unit `a : Fˣ`. -/
theorem unit_sq_sub_one_ne_one_char_two (a : Fˣ) :
    (a : F) ^ 2 - 1 ≠ 1 := by
  intro h
  have hsq : (a : F) ^ 2 = 0 := by
    calc (a : F) ^ 2 = ((a : F) ^ 2 - 1) + 1 := by ring
      _ = 1 + 1 := by rw [h]
      _ = 0 := CharTwo.add_self_eq_zero 1
  exact a.ne_zero (sq_eq_zero_iff.mp hsq)

variable [Fintype κ] [Fintype ν] [DecidableEq κ]

/-- **Lemma 4.6 (iff form on systematic unit scalings)** (lines 347–354 of
`arXiv:2306.00285v1`): over a finite field `F` of characteristic `2`, for a code `C` with
standard-form generator matrix `G = [I_k | P]` and `M = G * Gᵀ`, there exists a unit scaling
`a₀ : κ → Fˣ` of the first `κ` coordinates making `C.unitDiagScale (Sum.elim a₀ 1)` non-LCD if and
only if there exists `u : κ → F` with `∀ i, u i ≠ 1` such that `(M + Matrix.diagonal u).det = 0`. -/
theorem exists_not_isLCD_unitDiagScale_sumElim_iff_exists_det_add_diagonal_eq_zero [Finite F]
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P)) :
    (∃ a₀ : κ → Fˣ, ¬ (C.unitDiagScale (Sum.elim a₀ 1)).IsLCD) ↔
      ∃ u : κ → F, (∀ i, u i ≠ 1) ∧
        ((Matrix.fromCols (1 : Matrix κ κ F) P) * (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ +
          Matrix.diagonal u).det = 0 := by
  constructor
  · rintro ⟨a₀, ha₀⟩
    rw [isLCD_unitDiagScale_sumElim_one_iff_det_add_diagonal_ne_zero hG, not_not] at ha₀
    exact ⟨fun i ↦ (a₀ i : F) ^ 2 - 1, fun i ↦ unit_sq_sub_one_ne_one_char_two (a₀ i), ha₀⟩
  · rintro ⟨u, hu1, hdet⟩
    choose a₀ ha₀ using fun i ↦ exists_unit_sq_sub_one_eq_of_ne_one_char_two (hu1 i)
    refine ⟨a₀, ?_⟩
    rw [isLCD_unitDiagScale_sumElim_one_iff_det_add_diagonal_ne_zero hG, not_not]
    have hfun : (fun i ↦ (a₀ i : F) ^ 2 - 1) = u := funext ha₀
    rw [hfun]
    exact hdet

/-- **Lemma 4.6** (lines 347–354 of `arXiv:2306.00285v1`): over a finite field
`F` of characteristic `2`, if `C` has standard-form generator matrix `G = [I_k | P]` and
`M = G * Gᵀ`, and there exists `u : κ → F` with `∀ i, u i ≠ 1` and
`(M + Matrix.diagonal u).det = 0`, then `C` is not pure LCD. -/
theorem lemma46_not_isPureLCD_of_det_add_diagonal_eq_zero [Finite F]
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P))
    {u : κ → F} (hu : ∀ i, u i ≠ 1)
    (hdet :
      ((Matrix.fromCols (1 : Matrix κ κ F) P) * (Matrix.fromCols (1 : Matrix κ κ F) P)ᵀ +
        Matrix.diagonal u).det = 0) :
    ¬ C.IsPureLCD := by
  obtain ⟨a₀, ha₀⟩ :=
    (exists_not_isLCD_unitDiagScale_sumElim_iff_exists_det_add_diagonal_eq_zero hG).mpr
      ⟨u, hu, hdet⟩
  exact fun h ↦ ha₀ (Submodule.isPureLCD_def.mp h (Sum.elim a₀ 1))

end Lemma46

end Papers.arxiv_2306_00285

end
