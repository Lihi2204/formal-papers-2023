module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoko Chisaki, Ryoh Fuji-Hara, Nobuko
   Miyamoto, "GDD type Spanning Bipartite Block Designs", arXiv:2308.16402,
   https://arxiv.org/abs/2308.16402. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceMatrix
public import Papers.arxiv_2308_16402.Basic

import PaperLib.Combinatorics.BlockDesign.Hadamard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tile-Pasting Construction of GDD-Type SBBDs from `(r, λ)`-Designs and Difference Matrices

Formalization of Sections 4.1–4.2 of Shoko Chisaki, Ryoh Fuji-Hara, and Nobuko Miyamoto,
*"GDD type Spanning Bipartite Block Designs"* (`arXiv:2308.16402`): connections between
$(r, \lambda)$-designs, BIBDs, and symmetric BIBDs; generalized Hadamard matrices, column-shift
invariance, prime-power difference matrices, and tile-matrix Gram identities; the tile-pasting
theorem producing GDD-type $\mathrm{SBBD}^*(s, v, \eta b^2; (\eta b r, \eta b \lambda, \eta r^2,
\eta r^2))$; and repaired sufficient conditions for the spanning condition together with two
counterexamples refuting the raw $s > b - r$ criterion.

## Main declarations

- `Papers.arxiv_2308_16402.r_eq_k_of_isBIBD_card_eq`,
  `Papers.arxiv_2308_16402.isRLambdaDesign_of_isBIBD_card_eq`,
  `Papers.arxiv_2308_16402.isRLambdaDesign_of_isSymmetricBIBD`: symmetric BIBD replication
  identity $r = k$ and embedding of symmetric BIBDs into $(r, \lambda)$-designs.
- `Papers.arxiv_2308_16402.IsGeneralizedHadamardMatrix`,
  `Papers.arxiv_2308_16402.exists_isGeneralizedHadamardMatrix_of_isPrimePow`,
  `Papers.arxiv_2308_16402.isDifferenceMatrix_map_addEquiv`,
  `Papers.arxiv_2308_16402.tileMatrix_transpose_mul_self_of_isRLambda`,
  `Papers.arxiv_2308_16402.sum_tileMatrix_transpose_mul_of_isRLambda`: generalized Hadamard
  matrices, difference-matrix transport, and tile Gram identities.
- `Papers.arxiv_2308_16402.submatrixX_pasteTiles`,
  `Papers.arxiv_2308_16402.pasteTiles_card_blocks`,
  `Papers.arxiv_2308_16402.pasteTiles_isGDDTypeSBBDStar`,
  `Papers.arxiv_2308_16402.pasteTiles_transpose_mul_eq_kronecker`: main tile-pasting theorem
  and exact Kronecker decomposition of $X^\top X$.
- `Papers.arxiv_2308_16402.pasteTiles_isSpanningDesignMatrix`,
  `Papers.arxiv_2308_16402.pasteTiles_isGDDTypeSBBD`: repaired spanning theorem requiring
  nonempty blocks in $H$ and $> b - r$ distinct entries in every row of $D$.
- `Papers.arxiv_2308_16402.erratum1_counterexample_row_repetition`,
  `Papers.arxiv_2308_16402.erratum1_counterexample_empty_block`: counterexamples to the
  unrepaired spanning claim $s > b - r$.

## Source correspondence

- `GDD-SBBD.tex` (`arXiv:2308.16402`, Section 4):
  - Lines 341–350 (BIBDs and symmetric designs): `r_eq_k_of_isBIBD_card_eq`,
    `isRLambdaDesign_of_isBIBD_card_eq`, `isRLambdaDesign_of_isSymmetricBIBD`.
  - Lines 353–433 (Difference matrices):
    `IsGeneralizedHadamardMatrix`, `exists_isGeneralizedHadamardMatrix_of_isPrimePow`,
    `Matrix.IsDifferenceMatrix.add_col`, `Matrix.IsDifferenceMatrix.add_colFun`,
    `Matrix.IsDifferenceMatrix.shiftCol_left`, `Matrix.exists_isDifferenceMatrix_of_isPrimePow`,
    `tileMatrix_transpose_mul_self_of_isRLambda`, `Matrix.tileMatrix_transpose_mul_shift`,
    `sum_tileMatrix_transpose_mul_of_isRLambda`.
  - Lines 435–487: `submatrixX_pasteTiles`, `pasteTiles_card_blocks`,
    `pasteTiles_isGDDTypeSBBDStar`, `pasteTiles_transpose_mul_eq_kronecker`,
    `pasteTiles_isSpanningDesignMatrix`, `pasteTiles_isGDDTypeSBBD`.

## Formalization Notes

- `GDD-SBBD.tex` (`arXiv:2308.16402`, Section 4, line 464,
  Theorem 2.14; repeated in lines 615–616): the statement asserts that the pasted matrix $X$
  satisfies the spanning condition whenever $s > b - r$. Under the paper's definitions of
  $(r, \lambda)$-design and difference matrix, $s > b - r$ alone is insufficient for two reasons:
  1. **Row repetition in $D$**: a difference matrix can have fewer than $b - r + 1$ distinct
     entries in some row (for instance, row $0$ of the $\mathbb{F}_4$ multiplication table has
     only one distinct entry $0$). Taking $H$ to be the $(4, 3, 2)$-BIBD of all $3$-subsets of
     $\mathrm{Fin}\ 4$ and $D$ to be the $(4, 4; 1)$-DM over $\mathbb{F}_4$ gives $s = 4 > 4 - 3$
     with every block of $H$ nonempty, yet $\mathrm{pasteTiles}(H, D)$ fails the spanning
     condition (`erratum1_counterexample_row_repetition`).
  2. **Empty block in $H$**: an $(r, \lambda)$-design is not required to have nonzero block
     sizes, so it may contain an all-zero row; in any pasted matrix, shifts hitting that row
     yield a zero row in the corresponding submatrix $X_j$. Adjoining one empty block to the
     $(4, 3, 2)$-BIBD gives a $(3, 2)$-design with $v = 4$ and $b = 5$, and pasting with the
     column-shifted $(5, 5; 1)$-DM $D_{ij} = i j + [0, 0, 0, 1, 2]_j$ over $\mathbb{Z}/5$
     satisfies both $s = 5 > 5 - 3$ and $\ge 3$ distinct entries in every row of $D$, yet fails
     the spanning condition (`erratum1_counterexample_empty_block`).
  The repaired theorem (`pasteTiles_isSpanningDesignMatrix`, `pasteTiles_isGDDTypeSBBD`) adds the
  two hypotheses that $H$ has no empty block and every row of $D$ contains strictly more than
  $b - r$ distinct entries.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2308_16402

/-! ### Section 4.1: Symmetric BIBDs, Generalized Hadamard Matrices, and Tile Identities -/

section BIBDsAndDifferenceMatrices

/-- In an indexed `(v, k, lam)`-BIBD with `|V| = |B|`, `1 ≤ v`, `2 ≤ k`, and
`(k - 1) * r = (v - 1) * lam`, the replication number satisfies `r = k`. -/
theorem r_eq_k_of_isBIBD_card_eq {P B : Type*} [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k lam r : ℕ} (hB : BlockIncidence.IsBIBD blocks v k lam)
    (hcard : Fintype.card P = Fintype.card B) (hv : 1 ≤ v) (hk : 2 ≤ k)
    (hr : (k - 1) * r = (v - 1) * lam) : r = k := by
  have hmul := hB.card_blocks_mul_mul_sub_one_eq hk
  have hBv : Fintype.card B = v := hcard.symm.trans hB.card_points
  rw [hBv] at hmul
  have hmul' : v * (k * (k - 1)) = v * ((k - 1) * r) := by
    calc v * (k * (k - 1)) = v * (v - 1) * lam := hmul
      _ = v * ((v - 1) * lam) := by ring
      _ = v * ((k - 1) * r) := by rw [hr]
  have hcancel : k * (k - 1) = (k - 1) * r := Nat.mul_left_cancel hv hmul'
  rw [mul_comm] at hcancel
  exact (Nat.mul_left_cancel (by omega : 0 < k - 1) hcancel).symm

/-- Every indexed `(v, k, lam)`-BIBD with `|V| = |B|` and `2 ≤ k` gives a `(k, lam)`-design
incidence matrix. -/
theorem isRLambdaDesign_of_isBIBD_card_eq {P B : Type*} [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k lam : ℕ} (hB : BlockIncidence.IsBIBD blocks v k lam)
    (hcard : Fintype.card P = Fintype.card B) (hk : 2 ≤ k) :
    BlockDesign.IsRLambdaDesign (BlockDesign.incidenceMatrix blocks) k lam := by
  classical
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have : IsEmpty P := Fintype.card_eq_zero_iff.mp hB.card_points
    exact BlockDesign.isRLambdaDesign_incidenceMatrix_of_blocks
      (fun x ↦ (IsEmpty.false x).elim) (fun u ↦ (IsEmpty.false u).elim)
  · have hmul := hB.card_blocks_mul_mul_sub_one_eq hk
    have hBv : Fintype.card B = v := hcard.symm.trans hB.card_points
    rw [hBv] at hmul
    have hmul' : v * ((k - 1) * k) = v * ((v - 1) * lam) := by
      calc v * ((k - 1) * k) = v * (k * (k - 1)) := by ring
        _ = v * (v - 1) * lam := hmul
        _ = v * ((v - 1) * lam) := by ring
    exact BlockDesign.isRLambdaDesign_of_isBIBD hB hk (Nat.mul_left_cancel hv hmul')

/-- Every symmetric `(v, k, lam)`-BIBD with `2 ≤ k` induces a `(k, lam)`-design incidence matrix.
-/
theorem isRLambdaDesign_of_isSymmetricBIBD {V : Type*} [Fintype V] {B : Finset (Finset V)}
    {v k lam : ℕ} (hB : B.IsSymmetricBIBD v k lam) (hk : 2 ≤ k) :
    BlockDesign.IsRLambdaDesign (BlockDesign.incidenceMatrix fun b : B ↦ b.1) k lam := by
  have hcard : Fintype.card V = Fintype.card B := by
    rw [hB.isBIBD.card_ground, Fintype.card_coe, hB.card_blocks]
  exact isRLambdaDesign_of_isBIBD_card_eq (Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD) hcard hk

/-- A matrix `D : Matrix R C E` over a finite additive group `E` is a *generalized Hadamard
matrix* of index `η` if it is a difference matrix of index `η` with `Fintype.card C = η * |E|`. -/
def IsGeneralizedHadamardMatrix {R C E : Type*} [Fintype R] [Fintype C] [Fintype E] [AddGroup E]
    (D : Matrix R C E) (η : ℕ) : Prop :=
  D.IsDifferenceMatrix η ∧ Fintype.card C = η * Fintype.card E

/-- Definitional unfolding of `IsGeneralizedHadamardMatrix`. -/
lemma isGeneralizedHadamardMatrix_def {R C E : Type*} [Fintype R] [Fintype C] [Fintype E]
    [AddGroup E] (D : Matrix R C E) (η : ℕ) :
    IsGeneralizedHadamardMatrix D η =
      (D.IsDifferenceMatrix η ∧ Fintype.card C = η * Fintype.card E) := rfl

/-- Characterization of `IsGeneralizedHadamardMatrix`. -/
@[simp, grind =]
lemma isGeneralizedHadamardMatrix_iff {R C E : Type*} [Fintype R] [Fintype C] [Fintype E]
    [AddGroup E] {D : Matrix R C E} {η : ℕ} :
    IsGeneralizedHadamardMatrix D η ↔
      D.IsDifferenceMatrix η ∧ Fintype.card C = η * Fintype.card E := Iff.rfl

/-- Any generalized Hadamard matrix is square in index cardinalities (`|C| = |R|`). -/
lemma IsGeneralizedHadamardMatrix.card_cols_eq_card_rows {R C E : Type*} [Fintype R] [Fintype C]
    [Fintype E] [AddGroup E] {D : Matrix R C E} {η : ℕ}
    (hD : IsGeneralizedHadamardMatrix D η) : Fintype.card C = Fintype.card R :=
  hD.2.trans hD.1.card_rows.symm

/-- Shifting columns of a generalized Hadamard matrix over an abelian group preserves
`IsGeneralizedHadamardMatrix`. -/
theorem IsGeneralizedHadamardMatrix.add_colFun {R C E : Type*} [Fintype R] [Fintype C] [Fintype E]
    [AddCommGroup E] {D : Matrix R C E} {η : ℕ} (hD : IsGeneralizedHadamardMatrix D η)
    (c : C → E) : IsGeneralizedHadamardMatrix (Matrix.of fun i j ↦ D i j + c j) η :=
  ⟨hD.1.add_colFun c, hD.2⟩

/-- For every prime power `q`, there exists a `(q, q; 1)` generalized Hadamard matrix over an
abelian group of order `q`. -/
theorem exists_isGeneralizedHadamardMatrix_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (D : Matrix (Fin q) (Fin q) E),
      Fintype.card E = q ∧ IsGeneralizedHadamardMatrix D 1 := by
  obtain ⟨E, _, _, D, hcard, hDM⟩ := Matrix.exists_isDifferenceMatrix_of_isPrimePow hq
  exact ⟨E, inferInstance, inferInstance, D, hcard, hDM, by rw [Fintype.card_fin, one_mul, hcard]⟩

/-- Transporting entries of a difference matrix along an additive group equivalence preserves
`Matrix.IsDifferenceMatrix`. -/
theorem isDifferenceMatrix_map_addEquiv {R C E E' : Type*} [Fintype R] [Fintype E] [Fintype E']
    [AddGroup E] [AddGroup E'] {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η)
    (e : E ≃+ E') : (D.map e).IsDifferenceMatrix η := by
  classical
  rw [Matrix.isDifferenceMatrix_iff]
  have hcard : Fintype.card E' = Fintype.card E := Fintype.card_congr e.toEquiv.symm
  refine ⟨hD.card_rows.trans (by rw [hcard]), fun j₁ j₂ hj d' ↦ ?_⟩
  rw [← hD.card_filter_sub_eq hj (e.symm d')]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change e (D i j₁) - e (D i j₂) = d' ↔ D i j₁ - D i j₂ = e.symm d'
  exact ⟨fun h ↦ e.injective (by rw [map_sub, e.apply_symm_apply, h]),
         fun h ↦ by rw [← map_sub, h, e.apply_symm_apply]⟩

/-- Tile Gram identity for an `(r, lam)`-design: `(tileMatrix H y)ᵀ * tileMatrix H y =
r I + lam (J - I)`. -/
theorem tileMatrix_transpose_mul_self_of_isRLambda {E V : Type*} [Fintype E] [AddGroup E]
    [DecidableEq V] {H : Matrix E V ℝ} {r lam : ℕ} (hH : BlockDesign.IsRLambdaDesign H r lam)
    (y : E) :
    (Matrix.tileMatrix H y)ᵀ * Matrix.tileMatrix H y =
      (r : ℝ) • (1 : Matrix V V ℝ) + (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1) := by
  rw [Matrix.tileMatrix_transpose_mul_self, hH.transpose_mul_eq_add]

/-- Sum of cross-Gram products of tiles of an `(r, lam)`-design equals `r ^ 2 • J`. -/
theorem sum_tileMatrix_transpose_mul_of_isRLambda {E V : Type*} [Fintype E] [AddGroup E]
    {H : Matrix E V ℝ} {r lam : ℕ} (hH : BlockDesign.IsRLambdaDesign H r lam) (x : E) :
    ∑ y : E, (Matrix.tileMatrix H x)ᵀ * Matrix.tileMatrix H y =
      ((r : ℝ) ^ 2) • AssociationScheme.allOnes V ℝ :=
  Matrix.sum_tileMatrix_transpose_mul hH.col_sum x

end BIBDsAndDifferenceMatrices

/-! ### Section 4.2: Tile-Pasting Theorem, Repaired Spanning Condition, and Counterexamples -/

section TilePastingAndSpanning

/-- The `j`-th group submatrix `submatrixX (Matrix.pasteTiles H D) j` coincides with
`Matrix.pasteTilesColBlock H D j`. -/
@[simp, grind =]
theorem submatrixX_pasteTiles {E V I C : Type*} [Add E] (H : Matrix E V ℝ) (D : Matrix I C E)
    (j : C) : submatrixX (Matrix.pasteTiles H D) j = Matrix.pasteTilesColBlock H D j := rfl

/-- The row (block) cardinality of `Matrix.pasteTiles H D` for a difference matrix `D` of index
`η` equals `η * (Fintype.card E) ^ 2`. -/
theorem pasteTiles_card_blocks {R C E : Type*} [Fintype R] [Fintype E] [AddGroup E]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) :
    Fintype.card (R × E) = η * Fintype.card E ^ 2 := by
  rw [Fintype.card_prod, hD.card_rows]; ring

/-- Main tile-pasting theorem: pasting an `(r, lam)`-design `H : Matrix E V ℝ` along a
`(b, s; η)`-difference matrix `D : Matrix I C E` yields a GDD-type `SBBD*` with parameters
`(η * b * r, η * b * lam, η * r ^ 2, η * r ^ 2)` where `b = Fintype.card E`. -/
theorem pasteTiles_isGDDTypeSBBDStar {E V I C : Type*} [Fintype E] [Fintype I] [AddCommGroup E]
    {H : Matrix E V ℝ} {r lam : ℕ} (hH : BlockDesign.IsRLambdaDesign H r lam)
    {D : Matrix I C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) :
    IsGDDTypeSBBDStar (Matrix.pasteTiles H D)
      (η * Fintype.card E * r) (η * Fintype.card E * lam) (η * r ^ 2) (η * r ^ 2) := by
  classical
  refine ⟨⟨Matrix.isZeroOneMatrix_pasteTiles hH.isZeroOne D, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i j
    rw [submatrixX_pasteTiles, hH.pasteTilesColBlock_transpose_mul_self hD i]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      AssociationScheme.allOnes_apply, smul_eq_mul, mul_one, sub_self, mul_zero, add_zero]
    push_cast
    ring
  · intro i j j' hjj'
    rw [submatrixX_pasteTiles, hH.pasteTilesColBlock_transpose_mul_self hD i]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hjj',
      AssociationScheme.allOnes_apply, smul_eq_mul, mul_zero, sub_zero, mul_one, zero_add]
    push_cast
    ring
  · intro i i' hii' j
    rw [submatrixX_pasteTiles, submatrixX_pasteTiles,
      hH.pasteTilesColBlock_transpose_mul_of_ne hD hii']
    simp only [Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]
    push_cast
    ring
  · intro i i' hii' j j' _
    rw [submatrixX_pasteTiles, submatrixX_pasteTiles,
      hH.pasteTilesColBlock_transpose_mul_of_ne hD hii']
    simp only [Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]
    push_cast
    ring

/-- Exact Kronecker formula for the information matrix `Xᵀ * X` of a pasted design
`X = Matrix.pasteTiles H D`. -/
theorem pasteTiles_transpose_mul_eq_kronecker {E V I C : Type*} [Fintype E] [Fintype I]
    [AddCommGroup E] [DecidableEq C] [DecidableEq V]
    {H : Matrix E V ℝ} {r lam : ℕ} (hH : BlockDesign.IsRLambdaDesign H r lam)
    {D : Matrix I C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) :
    (Matrix.pasteTiles H D)ᵀ * Matrix.pasteTiles H D =
      (1 : Matrix C C ℝ) ⊗ₖ
        (((η * Fintype.card E : ℕ) : ℝ) •
          ((r : ℝ) • (1 : Matrix V V ℝ) + (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1))) +
      (AssociationScheme.allOnes C ℝ - 1) ⊗ₖ
        (((η : ℝ) * (r : ℝ) ^ 2) • AssociationScheme.allOnes V ℝ) :=
  hH.pasteTiles_transpose_mul_eq hD

/-- Repaired spanning condition for tile pasting: if `H` is an `(r, lam)`-design with no empty
block (`∀ x : E, ∃ v : V, H x v ≠ 0`) and every row `i : I` of `D` contains strictly more than
`Fintype.card E - r` distinct entries, then `Matrix.pasteTiles H D` satisfies
`IsSpanningDesignMatrix`. -/
theorem pasteTiles_isSpanningDesignMatrix {E V I C : Type*} [Fintype E] [DecidableEq E]
    [Fintype C] [AddGroup E] {H : Matrix E V ℝ} {r lam : ℕ}
    (hH : BlockDesign.IsRLambdaDesign H r lam) (D : Matrix I C E)
    (hnonempty : ∀ x : E, ∃ v : V, H x v ≠ 0)
    (hdistinct : ∀ i : I, Fintype.card E - r < (Finset.univ.image (D i)).card) :
    IsSpanningDesignMatrix (Matrix.pasteTiles H D) := by
  rw [isSpanningDesignMatrix_iff_of_isZeroOne (Matrix.isZeroOneMatrix_pasteTiles hH.isZeroOne D)]
  refine ⟨fun ⟨i, e⟩ j ↦ ?_, fun ⟨i, e⟩ v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hnonempty (e + D i j)
    exact ⟨v, (hH.isZeroOne (e + D i j) v).resolve_left hv⟩
  · let O : Finset E := Finset.univ.filter fun x : E ↦ H x v = 1
    let Z : Finset E := Finset.univ.filter fun x : E ↦ H x v = 0
    have hO_card : O.card = r := by
      have hsum : ∑ x : E, H x v = (O.card : ℝ) := by
        have hterm : ∀ x : E, H x v = if x ∈ O then (1 : ℝ) else 0 := fun x ↦ by
          rcases hH.isZeroOne x v with h0 | h1
          · have hnot : x ∉ O := by simp [O, h0]
            simp [h0, hnot]
          · have hmem : x ∈ O := by simp [O, h1]
            simp [h1, hmem]
        simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hcol := hH.col_sum v
      rw [hsum] at hcol
      exact Nat.cast_injective hcol
    have hZ_card : Z.card = Fintype.card E - r := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
        (p := fun x : E ↦ H x v = 1)
      have hZ_eq : Z = Finset.univ.filter (fun x : E ↦ ¬ H x v = 1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
        rcases hH.isZeroOne x v with hval | hval <;> simp [hval]
      rw [← hZ_eq, Finset.card_univ] at hsplit
      change O.card + Z.card = Fintype.card E at hsplit
      omega
    let S : Finset E := (Finset.univ.image (D i)).image (e + ·)
    have hS_card : Fintype.card E - r < S.card := by
      rw [Finset.card_image_of_injective _ (add_right_injective e)]
      exact hdistinct i
    have hnot : ¬ S ⊆ Z := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨x, hxS, hxZ⟩ := Finset.not_subset.mp hnot
    rw [Finset.mem_image] at hxS
    obtain ⟨d, hd, rfl⟩ := hxS
    rw [Finset.mem_image] at hd
    obtain ⟨j, -, rfl⟩ := hd
    have hne0 : H (e + D i j) v ≠ 0 := by
      intro h0
      exact hxZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    exact ⟨j, (hH.isZeroOne (e + D i j) v).resolve_left hne0⟩

/-- Repaired spanning GDD-type SBBD theorem for tile pasting: under the hypotheses of
`pasteTiles_isGDDTypeSBBDStar`, if `H` has no empty block and every row of `D` has strictly more
than `Fintype.card E - r` distinct entries, then `Matrix.pasteTiles H D` is a GDD-type `SBBD`. -/
theorem pasteTiles_isGDDTypeSBBD {E V I C : Type*} [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype C] [AddCommGroup E] {H : Matrix E V ℝ} {r lam : ℕ}
    (hH : BlockDesign.IsRLambdaDesign H r lam) {D : Matrix I C E} {η : ℕ}
    (hD : D.IsDifferenceMatrix η) (hnonempty : ∀ x : E, ∃ v : V, H x v ≠ 0)
    (hdistinct : ∀ i : I, Fintype.card E - r < (Finset.univ.image (D i)).card) :
    IsGDDTypeSBBD (Matrix.pasteTiles H D)
      (η * Fintype.card E * r) (η * Fintype.card E * lam) (η * r ^ 2) (η * r ^ 2) :=
  ⟨⟨(pasteTiles_isGDDTypeSBBDStar hH hD).1,
    pasteTiles_isSpanningDesignMatrix hH D hnonempty hdistinct⟩, rfl⟩

section Erratum1Counterexamples

private lemma card_pointPencil_eq_filter {P B : Type*} [Fintype B] [DecidableEq P]
    (blocks : B → Finset P) (v : P) :
    (BlockIncidence.pointPencil blocks v).card =
      (Finset.univ.filter fun b : B ↦ v ∈ blocks b).card := by
  classical
  congr 1
  ext l
  simp [BlockIncidence.mem_pointPencil]

/-- Incidence block family of the symmetric `(4, 3, 2)`-BIBD `powersetCard 3` on `Fin 4`,
indexed by any `4`-element type `E`. -/
noncomputable def ceABlocksOf {E : Type*} [Fintype E] (hcard : Fintype.card E = 4) :
    E → Finset (Fin 4) :=
  let B4 : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 3
  let hB4 : B4.card = 4 := Finset.isSymmetricBIBD_powersetCard_three_fin_four.card_blocks
  let e : E ≃ B4 := (Fintype.equivFinOfCardEq hcard).trans (B4.equivFinOfCardEq hB4).symm
  fun x ↦ (e x).1

/-- Definitional unfolding of `ceABlocksOf`. -/
lemma ceABlocksOf_def {E : Type*} [Fintype E] (hcard : Fintype.card E = 4) :
    ceABlocksOf hcard =
      (let B4 : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 3
      let hB4 : B4.card = 4 := Finset.isSymmetricBIBD_powersetCard_three_fin_four.card_blocks
      let e : E ≃ B4 := (Fintype.equivFinOfCardEq hcard).trans (B4.equivFinOfCardEq hB4).symm
      fun x ↦ (e x).1) := rfl

/-- Every block of `ceABlocksOf` has cardinality `3`. -/
lemma card_ceABlocksOf {E : Type*} [Fintype E] (hcard : Fintype.card E = 4) (x : E) :
    (ceABlocksOf hcard x).card = 3 := by
  dsimp [ceABlocksOf]
  exact (Finset.mem_powersetCard.mp ((Fintype.equivFinOfCardEq hcard).trans
    (((Finset.univ : Finset (Fin 4)).powersetCard 3).equivFinOfCardEq
      Finset.isSymmetricBIBD_powersetCard_three_fin_four.card_blocks).symm x).2).2

/-- Block-point incidence matrix of `ceABlocksOf`. -/
noncomputable def ceAIncidenceOf {E : Type*} [Fintype E] (hcard : Fintype.card E = 4) :
    Matrix E (Fin 4) ℝ :=
  BlockDesign.incidenceMatrix (ceABlocksOf hcard)

/-- Definitional unfolding of `ceAIncidenceOf`. -/
lemma ceAIncidenceOf_def {E : Type*} [Fintype E] (hcard : Fintype.card E = 4) :
    ceAIncidenceOf hcard = BlockDesign.incidenceMatrix (ceABlocksOf hcard) := rfl

/-- Entrywise evaluation of `ceAIncidenceOf`. -/
@[simp, grind =]
lemma ceAIncidenceOf_apply {E : Type*} [Fintype E] (hcard : Fintype.card E = 4)
    (x : E) (v : Fin 4) :
    ceAIncidenceOf hcard x v = if v ∈ ceABlocksOf hcard x then (1 : ℝ) else 0 :=
  BlockDesign.incidenceMatrix_apply (ceABlocksOf hcard) x v

/-- `ceAIncidenceOf` is a `(3, 2)`-design with no empty block. -/
theorem isRLambdaDesign_ceAIncidenceOf {E : Type*} [Fintype E] (hcard : Fintype.card E = 4) :
    BlockDesign.IsRLambdaDesign (ceAIncidenceOf hcard) 3 2 ∧
      ∀ x : E, ∃ v : Fin 4, ceAIncidenceOf hcard x v ≠ 0 := by
  classical
  let B4 : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 3
  let hB4 : B4.card = 4 := Finset.isSymmetricBIBD_powersetCard_three_fin_four.card_blocks
  let e : E ≃ B4 := (Fintype.equivFinOfCardEq hcard).trans (B4.equivFinOfCardEq hB4).symm
  have hbibd : BlockIncidence.IsBIBD (ceABlocksOf hcard) 4 3 2 :=
    (BlockIncidence.equiv_isBIBD_comp_iff (fun b : B4 ↦ b.1) e).mpr
      (Finset.isBIBD_iff_blockIncidence.mp Finset.isBIBD_powersetCard_three_fin_four)
  refine ⟨BlockDesign.isRLambdaDesign_of_isBIBD (r := 3) hbibd (by decide) (by decide), fun x ↦ ?_⟩
  have hpos : (ceABlocksOf hcard x).Nonempty :=
    Finset.card_pos.mp (by rw [card_ceABlocksOf]; decide)
  obtain ⟨v, hv⟩ := hpos
  exact ⟨v, by simp [hv]⟩

/-- Erratum 1 counterexample (a) (row repetition in `D`): pasting the `(4, 3, 2)`-BIBD incidence
matrix `ceAIncidenceOf` with `Matrix.galoisFieldMulDM 2 2` (`s = 4 > 4 - 3 = 1`) produces a
GDD-type `SBBD*(4, 4, 16; (12, 8, 9, 9))` that fails the spanning condition because row `0` of
the multiplication-table DM is identically `0`. -/
theorem not_isSpanningDesignMatrix_ceA {E : Type*} [Field E] [Fintype E]
    (hcard : Fintype.card E = 4) :
    IsGDDTypeSBBDStar (Matrix.pasteTiles (ceAIncidenceOf hcard) (Matrix.of ((· * ·) : E → E → E)))
        12 8 9 9 ∧
      ¬ IsSpanningDesignMatrix
        (Matrix.pasteTiles (ceAIncidenceOf hcard) (Matrix.of ((· * ·) : E → E → E))) := by
  have hRL := (isRLambdaDesign_ceAIncidenceOf hcard).1
  have hDM := Matrix.isDifferenceMatrix_mul_of_divisionRing E
  have hsbbd : IsGDDTypeSBBDStar
      (Matrix.pasteTiles (ceAIncidenceOf hcard) (Matrix.of ((· * ·) : E → E → E))) 12 8 9 9 := by
    simpa [hcard] using pasteTiles_isGDDTypeSBBDStar hRL hDM
  refine ⟨hsbbd, fun hspan ↦ ?_⟩
  have hspan' := (isSpanningDesignMatrix_iff_of_isZeroOne
    (Matrix.isZeroOneMatrix_pasteTiles hRL.isZeroOne (Matrix.of ((· * ·) : E → E → E)))).mp hspan
  have hex : ∃ x₀ : E, ceAIncidenceOf hcard x₀ 0 = 0 := by
    by_contra! hall
    have hall1 : ∀ x : E, ceAIncidenceOf hcard x 0 = 1 := fun x ↦
      (hRL.isZeroOne x 0).resolve_left (hall x)
    have hsum := hRL.col_sum 0
    simp_rw [hall1, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one] at hsum
    norm_num at hsum
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨j, hj⟩ := hspan'.2 (0, x₀) 0
  simp only [Matrix.pasteTiles_apply, Matrix.of_apply, zero_mul, add_zero] at hj
  rw [hx₀] at hj
  norm_num at hj

/-- Existential packaging of Erratum 1 counterexample (a) (row repetition in `D`). -/
theorem erratum1_counterexample_row_repetition :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E)
        (H : Matrix E (Fin 4) ℝ) (D : Matrix E E E),
      BlockDesign.IsRLambdaDesign H 3 2 ∧
        (∀ x : E, ∃ v : Fin 4, H x v ≠ 0) ∧
        D.IsDifferenceMatrix 1 ∧
        Fintype.card E = 4 ∧
        Fintype.card E > Fintype.card E - 3 ∧
        IsGDDTypeSBBDStar (Matrix.pasteTiles H D) 12 8 9 9 ∧
        ¬ IsSpanningDesignMatrix (Matrix.pasteTiles H D) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  exact ⟨GaloisField 2 2, inferInstance, inferInstance, ceAIncidenceOf hcard,
    Matrix.galoisFieldMulDM 2 2, (isRLambdaDesign_ceAIncidenceOf hcard).1,
    (isRLambdaDesign_ceAIncidenceOf hcard).2, Matrix.isDifferenceMatrix_galoisFieldMulDM 2 2,
    hcard, by omega, (not_isSpanningDesignMatrix_ceA hcard).1,
    (not_isSpanningDesignMatrix_ceA hcard).2⟩

/-- Five-block family on `Fin 4` consisting of an empty block at `0 : ZMod 5` and the four
$3$-subsets of `Fin 4` at `1, 2, 3, 4 : ZMod 5`. -/
def ceBBlocks (x : ZMod 5) : Finset (Fin 4) :=
  match x.val with
  | 0 => ∅
  | 1 => {1, 2, 3}
  | 2 => {0, 2, 3}
  | 3 => {0, 1, 3}
  | _ => {0, 1, 2}

/-- Definitional unfolding of `ceBBlocks`. -/
lemma ceBBlocks_def (x : ZMod 5) :
    ceBBlocks x =
      (match x.val with
      | 0 => ∅
      | 1 => {1, 2, 3}
      | 2 => {0, 2, 3}
      | 3 => {0, 1, 3}
      | _ => {0, 1, 2}) := rfl

/-- Evaluation of `ceBBlocks 0` as the empty block `∅`. -/
@[simp, grind =]
lemma ceBBlocks_zero : ceBBlocks 0 = ∅ := rfl

/-- Incidence matrix of `ceBBlocks`, forming a `(3, 2)`-design on `4` points and `5` blocks with
an empty block at `0`. -/
noncomputable def ceBIncidence : Matrix (ZMod 5) (Fin 4) ℝ :=
  BlockDesign.incidenceMatrix ceBBlocks

/-- Definitional unfolding of `ceBIncidence`. -/
lemma ceBIncidence_def : ceBIncidence = BlockDesign.incidenceMatrix ceBBlocks := rfl

/-- Entrywise evaluation of `ceBIncidence`. -/
@[simp, grind =]
lemma ceBIncidence_apply (x : ZMod 5) (v : Fin 4) :
    ceBIncidence x v = if v ∈ ceBBlocks x then (1 : ℝ) else 0 :=
  BlockDesign.incidenceMatrix_apply ceBBlocks x v

/-- `ceBIncidence` is a `(3, 2)`-design on `4` points and `5` blocks. -/
theorem isRLambdaDesign_ceBIncidence : BlockDesign.IsRLambdaDesign ceBIncidence 3 2 := by
  refine BlockDesign.isRLambdaDesign_incidenceMatrix_of_blocks (fun v ↦ ?_) (fun u v huv ↦ ?_)
  · rw [card_pointPencil_eq_filter]
    have hdeg : ∀ v : Fin 4, (Finset.univ.filter fun b : ZMod 5 ↦ v ∈ ceBBlocks b).card = 3 := by
      decide
    exact hdeg v
  · fin_cases u <;> revert v huv <;> decide

/-- Shifted multiplication-table `(5, 5; 1)`-difference matrix over `ZMod 5` defined by
`D i j = i * j + ![0, 0, 0, 1, 2] j`. -/
def ceBDiffMatrix : Matrix (ZMod 5) (ZMod 5) (ZMod 5) :=
  Matrix.of fun i j ↦ i * j + (![(0 : ZMod 5), 0, 0, 1, 2] : Fin 5 → ZMod 5) j

/-- Definitional unfolding of `ceBDiffMatrix`. -/
lemma ceBDiffMatrix_def :
    ceBDiffMatrix = Matrix.of
      fun i j : ZMod 5 ↦ i * j + (![(0 : ZMod 5), 0, 0, 1, 2] : Fin 5 → ZMod 5) j := rfl

/-- Entrywise evaluation of `ceBDiffMatrix`. -/
@[simp, grind =]
lemma ceBDiffMatrix_apply (i j : ZMod 5) :
    ceBDiffMatrix i j = i * j + (![(0 : ZMod 5), 0, 0, 1, 2] : Fin 5 → ZMod 5) j := rfl

/-- `ceBDiffMatrix` is a `(5, 5; 1)`-difference matrix over `ZMod 5` with at least `3 > 5 - 3`
distinct entries in every row. -/
theorem isDifferenceMatrix_ceBDiffMatrix :
    ceBDiffMatrix.IsDifferenceMatrix 1 ∧
      ∀ i : ZMod 5, 5 - 3 < (Finset.univ.image (ceBDiffMatrix i)).card := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul : (Matrix.of ((· * ·) : ZMod 5 → ZMod 5 → ZMod 5)).IsDifferenceMatrix 1 :=
    Matrix.isDifferenceMatrix_mul_of_divisionRing (ZMod 5)
  have hDM : ceBDiffMatrix.IsDifferenceMatrix 1 :=
    hmul.add_colFun (![(0 : ZMod 5), 0, 0, 1, 2] : Fin 5 → ZMod 5)
  refine ⟨hDM, ?_⟩
  decide

/-- Erratum 1 counterexample (b) (empty block in `H`):
`Matrix.pasteTiles ceBIncidence ceBDiffMatrix` is a GDD-type `SBBD*(5, 4, 25; (15, 10, 9, 9))`
whose `ceBDiffMatrix` satisfies both `s = 5 > 5 - 3` and `> 5 - 3` distinct entries per row, yet
fails `IsSpanningDesignMatrix` because `ceBIncidence 0` is the zero row. -/
theorem not_isSpanningDesignMatrix_ceB :
    IsGDDTypeSBBDStar (Matrix.pasteTiles ceBIncidence ceBDiffMatrix) 15 10 9 9 ∧
      ¬ IsSpanningDesignMatrix (Matrix.pasteTiles ceBIncidence ceBDiffMatrix) := by
  have hsbbd : IsGDDTypeSBBDStar (Matrix.pasteTiles ceBIncidence ceBDiffMatrix) 15 10 9 9 := by
    simpa [ZMod.card] using
      pasteTiles_isGDDTypeSBBDStar isRLambdaDesign_ceBIncidence isDifferenceMatrix_ceBDiffMatrix.1
  refine ⟨hsbbd, fun hspan ↦ ?_⟩
  have hrow0 : submatrixX (Matrix.pasteTiles ceBIncidence ceBDiffMatrix) 0 (0, 0) = 0 := by
    ext v
    simp [ceBDiffMatrix_apply, ceBBlocks_zero]
  exact hspan.1 0 (0, 0) hrow0

/-- Existential packaging of Erratum 1 counterexample (b) (empty block in `H`). -/
theorem erratum1_counterexample_empty_block :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (_ : DecidableEq E)
        (H : Matrix E (Fin 4) ℝ) (D : Matrix E E E),
      BlockDesign.IsRLambdaDesign H 3 2 ∧
        D.IsDifferenceMatrix 1 ∧
        Fintype.card E = 5 ∧
        Fintype.card E > Fintype.card E - 3 ∧
        (∀ i : E, Fintype.card E - 3 < (Finset.univ.image (D i)).card) ∧
        IsGDDTypeSBBDStar (Matrix.pasteTiles H D) 15 10 9 9 ∧
        ¬ IsSpanningDesignMatrix (Matrix.pasteTiles H D) :=
  ⟨ZMod 5, inferInstance, inferInstance, inferInstance, ceBIncidence, ceBDiffMatrix,
    isRLambdaDesign_ceBIncidence, isDifferenceMatrix_ceBDiffMatrix.1, ZMod.card 5, by decide,
    by simpa [ZMod.card] using isDifferenceMatrix_ceBDiffMatrix.2,
    not_isSpanningDesignMatrix_ceB.1, not_isSpanningDesignMatrix_ceB.2⟩

end Erratum1Counterexamples

end TilePastingAndSpanning

end Papers.arxiv_2308_16402
