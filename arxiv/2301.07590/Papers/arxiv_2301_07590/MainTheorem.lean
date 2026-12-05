module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Mizerka, Piotr W. Nowak, "On order
   units in the augmentation ideal", arXiv:2301.07590, https://arxiv.org/abs/2301.07590, DOI:
   https://doi.org/10.1090/proc/16699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07590.CodifferentialSurjectivity
public import Papers.arxiv_2301_07590.DiagonalOrderUnits

/-!
# Order Units in the Augmentation Ideal: Main Theorem and Matrix Preimages

This module completes the formalization of Sections 1 and 4 of Piotr Mizerka and Piotr W. Nowak,
*On order units in the augmentation ideal* (`arXiv:2301.07590`):

1. **Matrix realization of the codifferential map**: defines the `|S| × 1` column matrix
   `codiffColMatrix S` (`d = [1 - s]_{s ∈ S}`) and proves `(dᴴ * ξ * d) 0 0 = codiffMap S ξ` as
   well as `(dᴴ * d) 0 0 = □_1`.
2. **Main theorem**: proves by induction that for every group `G` with
   finite abelianization and finite generating set `S`, and every `n ≥ 1`, both `□_n` is an order
   unit in `I[G]` and `diag_{|S|}(□_n)` is an order unit in `M_{|S| × |S|}(I[G])` (including the
   normalized Ozawa element `□ = (1 / 4) • □_2`).
3. **Conceptual alternative proof of Ozawa's Lemma (Section 4, Remark 1)**: shows that when `G`
   has finite abelianization, `codiffMap S` maps `M_{|S| × |S|}(ℝ[G])` surjectively onto `I[G]`
   and sends the identity matrix `1` to `□_1 = Δ`, giving a direct transport proof that `Δ` is an
   order unit in `I[G]`.
4. **Order units in higher augmentation powers without finite abelianization (Remark 2)**:
   proves that `codiffMap S` maps `M_{|S| × |S|}(I[G]^m)` surjectively onto `I[G]^{m + 2}` for
   every finitely generated group `G`, removes the generating-set symmetry requirement from the
   general diagonal order-unit theorem via symmetrization, proves that iterating `D(diag(·))` maps
   an order unit `u` of `I[G]^{2 n₀}` to an order unit `u_n` of `I[G]^{2(n₀ + n)}`, and deduces
   Ozawa's observation that `□_2` and `□ = (1 / 4) • □_2` are order units in `I[G]^4` for every
   finitely generated group `G`.
5. **Explicit matrix preimages for `Δ²` and `Sq` (Section 4, Remark 3)**: proves
   `Δ² = codiffMap S (d * dᴴ)` and `Sq = codiffMap S (diag_{s ∈ S} ((1 - s)(1 - s)^*))`, and gives
   the four-way equivalence linking `Finite (Group.Abelianization G)`, `I[G]^2 = I[G]`,
   cohomological injectivity on `H¹`, and surjectivity of `augCodiffMap S`.

## Main declarations (in `namespace Papers.arxiv_2301_07590`)

- **Codifferential column matrix**: `codiffColMatrix`, `codiffColMatrix_def`,
  `codiffColMatrix_apply`, `codiffColMatrix_mem_augIdeal`, `conjTranspose_codiffColMatrix_mul_mul`,
  `conjTranspose_codiffColMatrix_mul_mul_apply`, `conjTranspose_codiffColMatrix_mul_self_apply`,
  `codiffMap_one_eq_laplacian`.
- **Main theorem**:
  `codiffMap_matrixIdealSubmodule_augIdeal_eq_of_augIdeal_sq_eq_self`,
  `codiffMap_matrixIdealSubmodule_augIdeal_eq_of_finite_abelianization`, `mainTheorem`,
  `isOrderUnit_squareElem`, `isOrderUnit_diagonal_fin_squareElem`,
  `isOrderUnit_diagonal_squareElem`, `isOrderUnit_ozawa_square`.
- **Section 4, Remark 1**: `codiffMap_top_eq_augIdeal`, `isOrderUnit_laplacian_via_codiffMap`.
- **Section 4, Remark 2**: `codiffMap_matrixIdealSubmodule_augIdeal_pow_eq`,
  `isOrderUnit_diagonal_of_closure_eq_top`, `iterCodiffDiag`, `iterCodiffDiag_zero`,
  `iterCodiffDiag_succ`, `iterCodiffDiag_succ_eq_codiffMap`, `iterCodiffDiag_one_eq_squareElem`,
  `iterCodiffDiag_eq_sum_wordProd`, `iterCodiffDiag_mem_augIdeal_pow`, `isOrderUnit_iterCodiffDiag`,
  `isOrderUnit_squareElem_augIdeal_pow_two_mul`, `isOrderUnit_squareElem_two_augIdeal_pow_four`,
  `isOrderUnit_ozawa_square_augIdeal_pow_four`.
- **Section 4, Remark 3 and four-way equivalence**:
  `codiffColMatrix_mul_conjTranspose_apply`, `squareElem_one_sq_eq_codiffMap`, `ozawaSqElem`,
  `ozawaSqElem_def`, `ozawaSqPreimage`, `ozawaSqPreimage_def`, `ozawaSqElem_eq_codiffMap`,
  `ozawaSqPreimage_mem_sumOfHermitianSquares`, `ozawaSqElem_mem_sumOfHermitianSquares`,
  `tfae_finite_abelianization_augIdeal_idempotent`.

## Source correspondence

`main.tex`:
- Section 1: `codiffColMatrix`,
  `conjTranspose_codiffColMatrix_mul_mul_apply`, `isOrderUnit_ozawa_square`.
-  & Section 4 proof: `mainTheorem`, `isOrderUnit_squareElem`,
  `isOrderUnit_diagonal_fin_squareElem`, `isOrderUnit_diagonal_squareElem`,
  `tfae_finite_abelianization_augIdeal_idempotent`.
- Section 4, Remark 1: `codiffMap_top_eq_augIdeal`, `isOrderUnit_laplacian_via_codiffMap`.
- Section 4, Remark 2: `codiffMap_matrixIdealSubmodule_augIdeal_pow_eq`,
  `isOrderUnit_diagonal_of_closure_eq_top`, `iterCodiffDiag`, `iterCodiffDiag_eq_sum_wordProd`,
  `isOrderUnit_iterCodiffDiag`, `isOrderUnit_squareElem_augIdeal_pow_two_mul`,
  `isOrderUnit_squareElem_two_augIdeal_pow_four`, `isOrderUnit_ozawa_square_augIdeal_pow_four`.
- Section 4, Remark 3: `codiffMap_one_eq_laplacian`,
  `codiffColMatrix_mul_conjTranspose_apply`, `squareElem_one_sq_eq_codiffMap`, `ozawaSqElem`,
  `ozawaSqPreimage`, `ozawaSqElem_eq_codiffMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_07590

open MonoidAlgebra
open scoped GroupStarAlgebra Matrix

/-! ### 1. Matrix representation of the codifferential map via $d = [1 - s]_{s \in S}$ -/

section CodiffColumnMatrix

variable {G : Type*} [Group G]

/-- The `|S| × 1` column matrix `d = [1 - s]_{s ∈ S}` of the `0`-codifferential map associated to
a finite subset `S : Finset G`. -/
noncomputable def codiffColMatrix (S : Finset G) :
    Matrix S (Fin 1) (MonoidAlgebra ℝ G) :=
  Matrix.of fun s _ ↦ (1 : MonoidAlgebra ℝ G) - single (s : G) 1

/-- Definitional entrywise formula for `codiffColMatrix`. -/
theorem codiffColMatrix_def (S : Finset G) :
    codiffColMatrix S =
      Matrix.of fun (s : S) (_ : Fin 1) ↦ (1 : MonoidAlgebra ℝ G) - single (s : G) 1 := by
  rfl

/-- Evaluation of `codiffColMatrix`. -/
@[simp, grind =]
theorem codiffColMatrix_apply (S : Finset G) (s : S) (j : Fin 1) :
    codiffColMatrix S s j = (1 : MonoidAlgebra ℝ G) - single (s : G) 1 := by
  rfl

/-- Every entry of `codiffColMatrix S` lies in `augIdeal ℝ G`. -/
theorem codiffColMatrix_mem_augIdeal (S : Finset G) (s : S) (j : Fin 1) :
    codiffColMatrix S s j ∈ augIdeal ℝ G := by
  rw [codiffColMatrix_apply]
  exact one_sub_single_mem_augIdeal (s : G)

/-- Matrix formula `(dᴴ * ξ * d) = [codiffMap S ξ]_{1 × 1}` for `d = codiffColMatrix S` (under
`open scoped GroupStarAlgebra Matrix`). -/
theorem conjTranspose_codiffColMatrix_mul_mul (S : Finset G)
    (ξ : Matrix S S (MonoidAlgebra ℝ G)) :
    (codiffColMatrix S)ᴴ * ξ * codiffColMatrix S = Matrix.of fun _ _ ↦ codiffMap S ξ := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, codiffColMatrix_apply,
    Matrix.of_apply, Finset.sum_mul, codiffMap_apply]
  rw [Finset.sum_comm]

/-- Single-entry formula `((dᴴ * ξ * d) 0 0) = codiffMap S ξ` for `d = codiffColMatrix S`. -/
theorem conjTranspose_codiffColMatrix_mul_mul_apply (S : Finset G)
    (ξ : Matrix S S (MonoidAlgebra ℝ G)) :
    ((codiffColMatrix S)ᴴ * ξ * codiffColMatrix S) 0 0 = codiffMap S ξ := by
  rw [conjTranspose_codiffColMatrix_mul_mul]
  rfl

/-- Evaluating `(dᴴ * d) 0 0` recovers the group Laplacian `squareElem S 1`. -/
theorem conjTranspose_codiffColMatrix_mul_self_apply (S : Finset G) :
    ((codiffColMatrix S)ᴴ * codiffColMatrix S) 0 0 = squareElem S 1 := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, squareElem_one_eq_laplacian]

/-- Evaluating `codiffMap S` on the identity matrix `1` yields `squareElem S 1`. -/
theorem codiffMap_one_eq_laplacian [DecidableEq G] (S : Finset G) :
    codiffMap S 1 = squareElem S 1 := by
  rw [← Matrix.diagonal_one, codiffMap_diagonal, squareElem_one_eq_laplacian]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_one]

end CodiffColumnMatrix

/-! ### 2. Main theorem and finite-abelianization surjectivity -/

section MainTheorem

/-- When `augIdeal ℝ G` is idempotent and `S` generates `G`, `codiffMap S` maps
`matrixIdealSubmodule S (augIdeal ℝ G)` onto `(augIdeal ℝ G).restrictScalars ℝ`. -/
theorem codiffMap_matrixIdealSubmodule_augIdeal_eq_of_augIdeal_sq_eq_self {G : Type*} [Group G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hidemp : augIdeal ℝ G ^ 2 = augIdeal ℝ G) :
    Submodule.map (codiffMap S) (matrixIdealSubmodule S (augIdeal ℝ G)) =
      (augIdeal ℝ G).restrictScalars ℝ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, _, rfl⟩
    exact codiffMap_mem_augIdeal S ξ
  · intro x hx
    obtain ⟨ξ, hξ⟩ := surjective_augCodiffMap_of_augIdeal_sq_eq_self hS hidemp ⟨x, hx⟩
    refine ⟨Matrix.of fun s t ↦ (ξ s t : MonoidAlgebra ℝ G), ?_, ?_⟩
    · exact mem_matrixIdealSubmodule_iff.mpr fun s t ↦ (ξ s t).2
    · have hval := congrArg Subtype.val hξ
      simpa only [val_augCodiffMap_apply, codiffMap_apply, Matrix.of_apply] using hval

/-- When `G` has finite abelianization and `S` generates `G`, `codiffMap S` maps
`matrixIdealSubmodule S (augIdeal ℝ G)` onto `(augIdeal ℝ G).restrictScalars ℝ`. -/
theorem codiffMap_matrixIdealSubmodule_augIdeal_eq_of_finite_abelianization {G : Type*} [Group G]
    [Finite (Group.Abelianization G)] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    Submodule.map (codiffMap S) (matrixIdealSubmodule S (augIdeal ℝ G)) =
      (augIdeal ℝ G).restrictScalars ℝ :=
  codiffMap_matrixIdealSubmodule_augIdeal_eq_of_augIdeal_sq_eq_self hS
    augIdeal_sq_eq_self_of_finite_abelianization

private lemma isOrderUnit_squareElem_and_diagonal_aux {G : Type*} [Group G] [DecidableEq G]
    [Finite (Group.Abelianization G)] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {n : ℕ} (hn : 1 ≤ n) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G).restrictScalars ℝ) (squareElem S n) ∧
      StarAlgebra.IsOrderUnit (matrixIdealSubmodule S (augIdeal ℝ G))
        (Matrix.diagonal fun _ : S ↦ squareElem S n) := by
  have hidemp : augIdeal ℝ G ^ 2 = augIdeal ℝ G := augIdeal_sq_eq_self_of_finite_abelianization
  have hsqSub :
      ((augIdeal ℝ G ^ 2).restrictScalars ℝ) = (augIdeal ℝ G).restrictScalars ℝ := by
    rw [hidemp]
  have hmatSub :
      matrixIdealSubmodule S (augIdeal ℝ G ^ 2) = matrixIdealSubmodule S (augIdeal ℝ G) := by
    rw [hidemp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [add_comm]
  induction k with
  | zero =>
    rw [Nat.zero_add]
    have h1 : StarAlgebra.IsOrderUnit ((augIdeal ℝ G).restrictScalars ℝ) (squareElem S 1) :=
      isOrderUnit_laplacian hS
    refine ⟨h1, ?_⟩
    rw [← hmatSub]
    exact isOrderUnit_diagonal_augIdeal_sq hS (hsqSub.symm ▸ h1)
  | succ k ih =>
    have hmap :
        Submodule.map (codiffMap S) (matrixIdealSubmodule S (augIdeal ℝ G)) =
          (augIdeal ℝ G).restrictScalars ℝ :=
      codiffMap_matrixIdealSubmodule_augIdeal_eq_of_finite_abelianization hS
    have hsucc :
        StarAlgebra.IsOrderUnit ((augIdeal ℝ G).restrictScalars ℝ) (squareElem S (k + 1 + 1)) := by
      rw [squareElem_succ_eq_codiffMap]
      exact ih.2.map_of_surjective (codiffMap S) hmap
        (fun _ hM ↦ star_mem_matrixIdealSubmodule_augIdeal hM)
        (codiffMap_star S) (fun _ hξ ↦ codiffMap_mem_sumOfHermitianSquares S hξ)
    refine ⟨hsucc, ?_⟩
    rw [← hmatSub]
    exact isOrderUnit_diagonal_augIdeal_sq hS (hsqSub.symm ▸ hsucc)

/-- Main theorem: if `G` has finite abelianization and `S : Finset G` is a
finite generating set of `G`, then for every `n ≥ 1`, `squareElem S n` (`□_n`) is an order unit
in `(augIdeal ℝ G).restrictScalars ℝ` and `Matrix.diagonal (fun _ : Fin S.card ↦ squareElem S n)`
(`diag_{|S|}(□_n)`) is an order unit in `matrixIdealSubmodule (Fin S.card) (augIdeal ℝ G)`. -/
theorem mainTheorem {G : Type*} [Group G] [Finite (Group.Abelianization G)] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {n : ℕ} (hn : 1 ≤ n) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G).restrictScalars ℝ) (squareElem S n) ∧
      StarAlgebra.IsOrderUnit (matrixIdealSubmodule (Fin S.card) (augIdeal ℝ G))
        (Matrix.diagonal fun _ : Fin S.card ↦ squareElem S n) := by
  classical
  have h := isOrderUnit_squareElem_and_diagonal_aux hS hn
  refine ⟨h.1, ?_⟩
  have hsq :
      StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ 2).restrictScalars ℝ) (squareElem S n) := by
    rw [augIdeal_sq_eq_self_of_finite_abelianization]
    exact h.1
  simpa only [augIdeal_sq_eq_self_of_finite_abelianization] using
    isOrderUnit_diagonal_augIdeal_sq (ι := Fin S.card) hS hsq

/-- Scalar order-unit part of `mainTheorem`: under `[Finite (Group.Abelianization G)]` and
`Subgroup.closure (S : Set G) = ⊤`, `squareElem S n` is an order unit in
`(augIdeal ℝ G).restrictScalars ℝ` for every `n ≥ 1`. -/
theorem isOrderUnit_squareElem {G : Type*} [Group G] [Finite (Group.Abelianization G)]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {n : ℕ} (hn : 1 ≤ n) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G).restrictScalars ℝ) (squareElem S n) :=
  (mainTheorem hS hn).1

/-- Arbitrary-size matrix order-unit part of `mainTheorem`: under
`[Finite (Group.Abelianization G)]` and `Subgroup.closure (S : Set G) = ⊤`,
`Matrix.diagonal (fun _ : Fin k ↦ squareElem S n)` is an order unit in
`matrixIdealSubmodule (Fin k) (augIdeal ℝ G)` for every `n ≥ 1` and `k : ℕ`. -/
theorem isOrderUnit_diagonal_fin_squareElem {G : Type*} [Group G]
    [Finite (Group.Abelianization G)] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    StarAlgebra.IsOrderUnit (matrixIdealSubmodule (Fin k) (augIdeal ℝ G))
      (Matrix.diagonal fun _ : Fin k ↦ squareElem S n) := by
  have hsq :
      StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ 2).restrictScalars ℝ) (squareElem S n) := by
    rw [augIdeal_sq_eq_self_of_finite_abelianization]
    exact isOrderUnit_squareElem hS hn
  simpa only [augIdeal_sq_eq_self_of_finite_abelianization] using
    isOrderUnit_diagonal_augIdeal_sq (ι := Fin k) hS hsq

/-- `S × S` matrix order-unit form of `mainTheorem`. -/
theorem isOrderUnit_diagonal_squareElem {G : Type*} [Group G] [DecidableEq G]
    [Finite (Group.Abelianization G)] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {n : ℕ} (hn : 1 ≤ n) :
    StarAlgebra.IsOrderUnit (matrixIdealSubmodule S (augIdeal ℝ G))
      (Matrix.diagonal fun _ : S ↦ squareElem S n) :=
  (isOrderUnit_squareElem_and_diagonal_aux hS hn).2

/-- Ozawa's normalized element `□ = (1 / 4) • □_2` is an order unit in
`(augIdeal ℝ G).restrictScalars ℝ` whenever `G` has finite abelianization and `S` is a finite
generating set of `G`. -/
theorem isOrderUnit_ozawa_square {G : Type*} [Group G] [Finite (Group.Abelianization G)]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G).restrictScalars ℝ)
      ((4 : ℝ)⁻¹ • squareElem S 2) :=
  (isOrderUnit_squareElem hS (by decide : 1 ≤ 2)).smul_of_pos (by positivity)

end MainTheorem

/-! ### 3. Section 4, Remark 1: alternative proof of Ozawa's Lemma via `codiffMap` -/

section RemarkOne

/-- When `G` has finite abelianization and `S` generates `G`, the ambient codifferential map
`codiffMap S : Matrix S S (MonoidAlgebra ℝ G) →ₗ[ℝ] MonoidAlgebra ℝ G` maps `⊤` onto
`(augIdeal ℝ G).restrictScalars ℝ`. -/
theorem codiffMap_top_eq_augIdeal {G : Type*} [Group G] [Finite (Group.Abelianization G)]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    Submodule.map (codiffMap S) ⊤ = (augIdeal ℝ G).restrictScalars ℝ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, _, rfl⟩
    exact codiffMap_mem_augIdeal S ξ
  · have hle :
        (augIdeal ℝ G).restrictScalars ℝ ≤
          Submodule.map (codiffMap S) (matrixIdealSubmodule S (augIdeal ℝ G)) :=
      (codiffMap_matrixIdealSubmodule_augIdeal_eq_of_finite_abelianization hS).symm.le
    exact hle.trans (Submodule.map_mono le_top)

/-- Section 4, Remark 1: alternative proof that the Laplacian `□_1` is an order unit in `I[G]`
when `G` has finite abelianization, obtained by transporting `1 : Matrix S S (ℝ[G])` along the
surjective positive `⋆`-linear map `codiffMap S : M_S(ℝ[G]) → I[G]`. -/
theorem isOrderUnit_laplacian_via_codiffMap {G : Type*} [Group G]
    [Finite (Group.Abelianization G)] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G).restrictScalars ℝ) (squareElem S 1) := by
  classical
  have h1 :
      StarAlgebra.IsOrderUnit (⊤ : Submodule ℝ (Matrix S S (MonoidAlgebra ℝ G))) 1 :=
    StarAlgebra.isOrderUnit_top_one_matrix_monoidAlgebra
  have hmap := h1.map_of_surjective (codiffMap S) (codiffMap_top_eq_augIdeal hS)
    (fun _ _ ↦ Submodule.mem_top) (codiffMap_star S)
    (fun _ hξ ↦ codiffMap_mem_sumOfHermitianSquares S hξ)
  rwa [codiffMap_one_eq_laplacian] at hmap

end RemarkOne

/-! ### 4. Section 4, Remark 2: order units in `I^{2(n₀+n)}[G]` for any finitely generated `G` -/

section RemarkTwo

/-- Without assuming finite abelianization, for any finite generating set `S` of `G` and any
`m : ℕ`, `codiffMap S` maps `matrixIdealSubmodule S (augIdeal ℝ G ^ m)` onto
`(augIdeal ℝ G ^ (m + 2)).restrictScalars ℝ`. -/
theorem codiffMap_matrixIdealSubmodule_augIdeal_pow_eq {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (m : ℕ) :
    Submodule.map (codiffMap S) (matrixIdealSubmodule S (augIdeal ℝ G ^ m)) =
      (augIdeal ℝ G ^ (m + 2)).restrictScalars ℝ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact codiffMap_mem_augIdeal_pow S m hξ
  · intro x hx
    obtain ⟨ξ, hξmem, hxrepr⟩ := exists_matrix_repr_of_mem_augIdeal_pow_add_two hS m hx
    refine ⟨Matrix.of ξ, mem_matrixIdealSubmodule_iff.mpr fun s t ↦ hξmem s t, ?_⟩
    simpa only [codiffMap_apply, Matrix.of_apply] using hxrepr.symm

/-- Symmetry-free general diagonal order-unit theorem: for any finite generating set `S : Finset G`
(without requiring `S = S⁻¹`), any `n : ℕ`, and any finite index type `ι`, if `u` is an order unit
in `(augIdeal ℝ G ^ (2 * n)).restrictScalars ℝ`, then `Matrix.diagonal (fun _ : ι ↦ u)` is an
order unit in `matrixIdealSubmodule ι (augIdeal ℝ G ^ (2 * n))`. -/
theorem isOrderUnit_diagonal_of_closure_eq_top {G : Type*} [Group G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {n : ℕ}
    {u : MonoidAlgebra ℝ G}
    (hu : StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ (2 * n)).restrictScalars ℝ) u) :
    StarAlgebra.IsOrderUnit (matrixIdealSubmodule ι (augIdeal ℝ G ^ (2 * n)))
      (Matrix.diagonal fun _ : ι ↦ u) := by
  classical
  let S' : Finset G := S ∪ S.image (·⁻¹)
  have hS'_gen : Subgroup.closure (S' : Set G) = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact Subgroup.closure_mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
  have hS'_symm : ∀ s ∈ S', s⁻¹ ∈ S' := by
    intro s hs
    rcases Finset.mem_union.mp hs with hsS | hsImg
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hsS, rfl⟩)
    · rcases Finset.mem_image.mp hsImg with ⟨t, htS, rfl⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ htS
  exact isOrderUnit_diagonal_of_isOrderUnit_augIdeal_pow hS'_gen hS'_symm hu

/-- Iterated diagonal codifferential `u_n` defined recursively from `u : MonoidAlgebra ℝ G` by
`u_0 = u` and `u_{n + 1} = ∑_{s ∈ S} (1 - s)^* u_n (1 - s) = D(diag(u_n))` (under
`open scoped GroupStarAlgebra`). -/
noncomputable def iterCodiffDiag {G : Type*} [Group G] (S : Finset G) (u : MonoidAlgebra ℝ G) :
    ℕ → MonoidAlgebra ℝ G
  | 0 => u
  | n + 1 =>
    ∑ s : S,
      star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * iterCodiffDiag S u n *
        ((1 : MonoidAlgebra ℝ G) - single (s : G) 1)

/-- Base case `iterCodiffDiag S u 0 = u`. -/
@[simp, grind =]
theorem iterCodiffDiag_zero {G : Type*} [Group G] (S : Finset G) (u : MonoidAlgebra ℝ G) :
    iterCodiffDiag S u 0 = u := by
  rfl

/-- Recursive step for `iterCodiffDiag S u (n + 1)`. -/
theorem iterCodiffDiag_succ {G : Type*} [Group G] (S : Finset G) (u : MonoidAlgebra ℝ G)
    (n : ℕ) :
    iterCodiffDiag S u (n + 1) =
      ∑ s : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * iterCodiffDiag S u n *
          ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) := by
  rfl

/-- Codifferential identity `iterCodiffDiag S u (n + 1) = D(diag(iterCodiffDiag S u n))`. -/
theorem iterCodiffDiag_succ_eq_codiffMap {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (u : MonoidAlgebra ℝ G) (n : ℕ) :
    iterCodiffDiag S u (n + 1) =
      codiffMap S (Matrix.diagonal fun _ : S ↦ iterCodiffDiag S u n) := by
  rw [codiffMap_diagonal, iterCodiffDiag_succ]

/-- Starting at `u = 1` recovers `squareElem S n`. -/
theorem iterCodiffDiag_one_eq_squareElem {G : Type*} [Group G] (S : Finset G) (n : ℕ) :
    iterCodiffDiag S 1 n = squareElem S n := by
  induction n with
  | zero => rw [iterCodiffDiag_zero, squareElem_zero]
  | succ n ih => rw [iterCodiffDiag_succ, squareElem_succ, ih]

/-- Explicit word-product sum formula
`iterCodiffDiag S u n = ∑_{w : Fin n → S} (augWordProd ℝ w)^* * u * (augWordProd ℝ w)`. -/
theorem iterCodiffDiag_eq_sum_wordProd {G : Type*} [Group G] (S : Finset G)
    (u : MonoidAlgebra ℝ G) (n : ℕ) :
    iterCodiffDiag S u n =
      ∑ w : Fin n → S,
        star (augWordProd ℝ (fun i ↦ (w i : G))) * u * augWordProd ℝ (fun i ↦ (w i : G)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [iterCodiffDiag_succ, ih]
    let e : (Fin n → S) × S ≃ (Fin (n + 1) → S) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun w ↦ (fun i ↦ w i.castSucc, w (Fin.last n))
        left_inv := fun p ↦ by
          apply Prod.ext
          · funext i
            exact Fin.snoc_castSucc (α := fun _ ↦ S) p.2 p.1 i
          · exact Fin.snoc_last (α := fun _ ↦ S) p.2 p.1
        right_inv := fun w ↦ Fin.snoc_init_self w }
    symm
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hword :
        augWordProd ℝ (fun i : Fin (n + 1) ↦ (e (v, s) i : G)) =
          augWordProd ℝ (fun i : Fin n ↦ (v i : G)) *
            ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) := by
      rw [augWordProd_snoc]
      congr 1
      · congr 1
        funext i
        exact congrArg Subtype.val (Fin.snoc_castSucc (α := fun _ ↦ S) s v i)
      · exact congrArg (fun x : S ↦ (1 : MonoidAlgebra ℝ G) - single (x : G) 1)
          (Fin.snoc_last (α := fun _ ↦ S) s v)
    rw [hword, star_mul]
    simp only [mul_assoc]

/-- If `u ∈ augIdeal ℝ G ^ m`, then `iterCodiffDiag S u n ∈ augIdeal ℝ G ^ (m + 2 * n)`. -/
theorem iterCodiffDiag_mem_augIdeal_pow {G : Type*} [Group G] (S : Finset G) {m : ℕ}
    {u : MonoidAlgebra ℝ G} (hu : u ∈ augIdeal ℝ G ^ m) (n : ℕ) :
    iterCodiffDiag S u n ∈ augIdeal ℝ G ^ (m + 2 * n) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    classical
    rw [iterCodiffDiag_succ_eq_codiffMap,
      show m + 2 * (n + 1) = (m + 2 * n) + 2 by omega]
    exact codiffMap_mem_augIdeal_pow S (m + 2 * n)
      (diagonal_const_mem_matrixIdealSubmodule ih)

/-- Section 4, Remark 2: for any group `G` generated by a finite set `S` (without assuming finite
abelianization or symmetry of `S`), if `u` is an order unit in
`(augIdeal ℝ G ^ (2 * n₀)).restrictScalars ℝ`, then `iterCodiffDiag S u n` is an order unit in
`(augIdeal ℝ G ^ (2 * (n₀ + n))).restrictScalars ℝ`. -/
theorem isOrderUnit_iterCodiffDiag {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {n₀ : ℕ} {u : MonoidAlgebra ℝ G}
    (hu : StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ (2 * n₀)).restrictScalars ℝ) u) (n : ℕ) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ (2 * (n₀ + n))).restrictScalars ℝ)
      (iterCodiffDiag S u n) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    classical
    have hdiag :
        StarAlgebra.IsOrderUnit (matrixIdealSubmodule S (augIdeal ℝ G ^ (2 * (n₀ + n))))
          (Matrix.diagonal fun _ : S ↦ iterCodiffDiag S u n) :=
      isOrderUnit_diagonal_of_closure_eq_top hS ih
    have hmap :=
      codiffMap_matrixIdealSubmodule_augIdeal_pow_eq hS (2 * (n₀ + n))
    have hpow : 2 * (n₀ + n) + 2 = 2 * (n₀ + (n + 1)) := by omega
    rw [iterCodiffDiag_succ_eq_codiffMap, ← hpow]
    exact hdiag.map_of_surjective (codiffMap S) hmap
      (fun _ hM ↦ star_mem_matrixIdealSubmodule_augIdeal_pow (2 * (n₀ + n)) hM)
      (codiffMap_star S) (fun _ hξ ↦ codiffMap_mem_sumOfHermitianSquares S hξ)

/-- For any group `G` generated by a finite set `S` and any `n : ℕ`, `squareElem S n` (`□_n`) is
an order unit in `(augIdeal ℝ G ^ (2 * n)).restrictScalars ℝ`. -/
theorem isOrderUnit_squareElem_augIdeal_pow_two_mul {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ (2 * n)).restrictScalars ℝ) (squareElem S n) := by
  have h1 :
      StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ (2 * 0)).restrictScalars ℝ)
        (1 : MonoidAlgebra ℝ G) := by
    rw [mul_zero, Submodule.pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top]
    exact StarAlgebra.isOrderUnit_top_one_monoidAlgebra
  simpa [iterCodiffDiag_one_eq_squareElem] using isOrderUnit_iterCodiffDiag hS h1 n

/-- Ozawa's observation (Section 4, Remark 2): for any group `G` generated by a finite set `S`,
`□_2 = squareElem S 2` is an order unit in `(augIdeal ℝ G ^ 4).restrictScalars ℝ`. -/
theorem isOrderUnit_squareElem_two_augIdeal_pow_four {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ 4).restrictScalars ℝ) (squareElem S 2) := by
  simpa only [show 2 * 2 = 4 by rfl] using isOrderUnit_squareElem_augIdeal_pow_two_mul hS 2

/-- Normalized Ozawa's observation: for any group `G` generated by a finite set `S`,
`□ = (1 / 4) • squareElem S 2` is an order unit in `(augIdeal ℝ G ^ 4).restrictScalars ℝ`. -/
theorem isOrderUnit_ozawa_square_augIdeal_pow_four {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ G ^ 4).restrictScalars ℝ) ((4 : ℝ)⁻¹ • squareElem S 2) :=
  (isOrderUnit_squareElem_two_augIdeal_pow_four hS).smul_of_pos (by positivity)

end RemarkTwo

/-! ### 5. Section 4, Remark 3 and four-way equivalence -/

section RemarkThreeAndEquivalence

/-- Entrywise formula for `d * dᴴ` in `Matrix S S (MonoidAlgebra ℝ G)`: its `(s, t)`-entry is
`(1 - s) * (1 - t)^*`. -/
theorem codiffColMatrix_mul_conjTranspose_apply {G : Type*} [Group G] (S : Finset G) (s t : S) :
    (codiffColMatrix S * (codiffColMatrix S)ᴴ) s t =
      ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
        star ((1 : MonoidAlgebra ℝ G) - single (t : G) 1) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Section 4, Remark 3(1): `□_1 ^ 2 = Δ ^ 2 = D(d * dᴴ)`. -/
theorem squareElem_one_sq_eq_codiffMap {G : Type*} [Group G] (S : Finset G) :
    squareElem S 1 ^ 2 = codiffMap S (codiffColMatrix S * (codiffColMatrix S)ᴴ) := by
  symm
  rw [← conjTranspose_codiffColMatrix_mul_mul_apply, ← conjTranspose_codiffColMatrix_mul_self_apply]
  have hassoc :
      (codiffColMatrix S)ᴴ * (codiffColMatrix S * (codiffColMatrix S)ᴴ) * codiffColMatrix S =
        ((codiffColMatrix S)ᴴ * codiffColMatrix S) *
          ((codiffColMatrix S)ᴴ * codiffColMatrix S) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, sq, Matrix.mul_apply, Fin.sum_univ_one]

/-- The element `Sq = ∑_{s ∈ S} ((1 - s)^* (1 - s))^2` in `MonoidAlgebra ℝ G` (under
`open scoped GroupStarAlgebra`). -/
noncomputable def ozawaSqElem {G : Type*} [Group G] (S : Finset G) : MonoidAlgebra ℝ G :=
  ∑ s : S,
    (star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
        ((1 : MonoidAlgebra ℝ G) - single (s : G) 1)) ^
      2

/-- Definitional formula for `ozawaSqElem`. -/
theorem ozawaSqElem_def {G : Type*} [Group G] (S : Finset G) :
    ozawaSqElem S =
      ∑ s : S,
        (star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
            ((1 : MonoidAlgebra ℝ G) - single (s : G) 1)) ^
          2 := by
  rfl

/-- The diagonal matrix `diag_{s ∈ S} ((1 - s)(1 - s)^*)` serving as explicit preimage of
`ozawaSqElem S` under `codiffMap S`. -/
noncomputable def ozawaSqPreimage {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    Matrix S S (MonoidAlgebra ℝ G) :=
  Matrix.diagonal fun s : S ↦
    ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
      star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1)

/-- Definitional formula for `ozawaSqPreimage`. -/
theorem ozawaSqPreimage_def {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    ozawaSqPreimage S =
      Matrix.diagonal fun s : S ↦
        ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
          star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) := by
  rfl

/-- Section 4, Remark 3(2): `Sq = D(ozawaSqPreimage S)`. -/
theorem ozawaSqElem_eq_codiffMap {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    ozawaSqElem S = codiffMap S (ozawaSqPreimage S) := by
  rw [ozawaSqElem_def, ozawaSqPreimage_def, codiffMap_diagonal]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sq]
  simp only [mul_assoc]

/-- The matrix preimage `ozawaSqPreimage S` is a sum of Hermitian squares in
`Matrix S S (MonoidAlgebra ℝ G)`. -/
theorem ozawaSqPreimage_mem_sumOfHermitianSquares {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) :
    ozawaSqPreimage S ∈
      StarAlgebra.sumOfHermitianSquares (Matrix S S (MonoidAlgebra ℝ G)) := by
  rw [ozawaSqPreimage_def]
  exact StarAlgebra.diagonal_mem_sumOfHermitianSquares fun s ↦
    StarAlgebra.mul_star_self_mem_sumOfHermitianSquares _

/-- `ozawaSqElem S` is a sum of Hermitian squares in `MonoidAlgebra ℝ G`. -/
theorem ozawaSqElem_mem_sumOfHermitianSquares {G : Type*} [Group G] (S : Finset G) :
    ozawaSqElem S ∈ StarAlgebra.sumOfHermitianSquares (MonoidAlgebra ℝ G) := by
  classical
  rw [ozawaSqElem_eq_codiffMap]
  exact codiffMap_mem_sumOfHermitianSquares S (ozawaSqPreimage_mem_sumOfHermitianSquares S)

open CategoryTheory in
/-- Four-way equivalence for a group `G` generated by a finite set `S : Finset G`:
1. `Group.Abelianization G` is finite,
2. `augIdeal ℝ G` is idempotent (`(augIdeal ℝ G) ^ 2 = augIdeal ℝ G`),
3. first group cohomology `H¹(G, M) → H¹(G, N)` is injective for every inclusion `ι : M ⟶ N` of a
   trivial `G`-representation `M` into an `ℝ`-linear `G`-representation `N`, and
4. `augCodiffMap S : M_{|S| × |S|}(I[G]) → I[G]` is surjective. -/
theorem tfae_finite_abelianization_augIdeal_idempotent {G : Type} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    List.TFAE
      [ Finite (Group.Abelianization G),
        augIdeal ℝ G ^ 2 = augIdeal ℝ G,
        ∀ (M N : Rep ℝ G) [M.IsTrivial] (ι : M ⟶ N),
          Function.Injective ι.hom →
            Function.Injective (groupCohomology.map (MonoidHom.id G) ι 1),
        Function.Surjective (augCodiffMap S) ] := by
  have hfg : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  have htfae3 := tfae_augIdeal_idempotent S hS
  tfae_have 1 ↔ 2 := (augIdeal_sq_eq_self_iff_finite_abelianization (K := ℝ) (G := G)).symm
  tfae_have 2 ↔ 3 := htfae3 (augIdeal ℝ G ^ 2 = augIdeal ℝ G) (by simp) _ (by simp)
  tfae_have 3 ↔ 4 := htfae3 _ (by simp) (Function.Surjective (augCodiffMap S)) (by simp)
  tfae_finish

end RemarkThreeAndEquivalence

end Papers.arxiv_2301_07590
