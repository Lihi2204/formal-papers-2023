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

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decomposition Method for GDD-Type Spanning Bipartite Block Designs

Formalization of Section 5 of Shoko Chisaki, Ryoh Fuji-Hara, and Nobuko Miyamoto,
*"GDD type Spanning Bipartite Block Designs"* (`arXiv:2308.16402`): partitioned
$(r, \lambda)$-design incidence matrices $H_1, \dots, H_m$, shifted tile matrices $T_y^{(i)}$,
tile-pasting over
part-wise difference matrices $D^{(i)}$, diagonal and off-diagonal block-Gram decompositions for
$X_j^\top X_{j'}$, repaired uniform-part and general per-part $(r_i, \lambda_i)$ constructions of
GDD-type $\mathrm{SBBD}^*$ and $\mathrm{SBBD}$, appending an all-ones block to obtain an
$(r + 1, \lambda + 1)$-design, the explicit $5 \times 5$ construction on $50$ blocks, and three
formal counterexamples documenting discrepancies in the Section 5 theorem statement.

## Main declarations

- **Partitioned incidence & tile matrices**:
  - `Papers.arxiv_2308_16402.stackedIncidence`,
    `Papers.arxiv_2308_16402.decompPasteMatrix`,
    `Papers.arxiv_2308_16402.isZeroOneMatrix_stackedIncidence`,
    `Papers.arxiv_2308_16402.isZeroOneMatrix_decompPasteMatrix`: vertical stacking of part
    incidence matrices $H_i$ and part-wise tile pasting $X$.
  - `Papers.arxiv_2308_16402.sum_transpose_mul_eq_of_isRLambdaDesign`,
    `Papers.arxiv_2308_16402.sum_tileMatrix_transpose_mul_eq_of_isRLambdaDesign`,
    `Papers.arxiv_2308_16402.part_tileMatrix_transpose_mul_shift`,
    `Papers.arxiv_2308_16402.sum_part_tileMatrix_transpose_mul_add`: part-wise Gram sums,
    tile shift invariance, and all-shift cross-Gram sums.
- **Block-Gram decomposition & repaired decomposition theorems**:
  - `Papers.arxiv_2308_16402.decompPasteMatrix_submatrixX_transpose_mul_self`,
    `Papers.arxiv_2308_16402.decompPasteMatrix_submatrixX_transpose_mul_of_ne`,
    `Papers.arxiv_2308_16402.decompPasteMatrix_card_rows`: exact block-Gram formulas and row
    counts for `decompPasteMatrix H D`.
  - `Papers.arxiv_2308_16402.decompPasteMatrix_isGDDTypeSBBDStar_of_card_eq`,
    `Papers.arxiv_2308_16402.decompPasteMatrix_transpose_mul_eq_kronecker_of_card_eq`,
    `Papers.arxiv_2308_16402.isSpanningDesignMatrix_decompPasteMatrix`,
    `Papers.arxiv_2308_16402.decompPasteMatrix_isGDDTypeSBBD_of_card_eq`: repaired uniform-part
    $\mathrm{SBBD}^*$ and spanning $\mathrm{SBBD}$ theorems with
    $(\mu, \lambda_{12}) = (\eta b_0 r, \eta b_0 \lambda)$.
  - `Papers.arxiv_2308_16402.decompPasteMatrix_isGDDTypeSBBDStar_of_part_isRLambdaDesign`,
    `Papers.arxiv_2308_16402.decompPasteMatrix_isGDDTypeSBBD_of_part_isRLambdaDesign`,
    `Papers.arxiv_2308_16402.appendFullBlock`,
    `Papers.arxiv_2308_16402.appendFullBlock_isRLambdaDesign`: general per-part
    $(r_i, \lambda_i)$-design construction for possibly unequal part sizes $b_i$, and appending the
    all-ones block $V$.
- **Section 5 $5 \times 5$ example (`ex5DesignMatrix`)**:
  - `Papers.arxiv_2308_16402.ex5H₁`, `Papers.arxiv_2308_16402.ex5H₂`,
    `Papers.arxiv_2308_16402.ex5D`, `Papers.arxiv_2308_16402.ex5DesignMatrix`,
    `Papers.arxiv_2308_16402.isRLambdaDesign_ex5Stacked`,
    `Papers.arxiv_2308_16402.isDifferenceMatrix_ex5D`,
    `Papers.arxiv_2308_16402.isGDDTypeSBBD_ex5DesignMatrix`,
    `Papers.arxiv_2308_16402.ex5DesignMatrix_transpose_mul`: realization of a GDD-type
    $\mathrm{SBBD}(5, 5, 50; (30, 15, 18, 18))$ under standard Lean axioms.
- **Disproofs for the Section 5 theorem statement**:
  - `Papers.arxiv_2308_16402.not_isGDDTypeSBBDStar_ex5DesignMatrix_unnormalized`,
    `Papers.arxiv_2308_16402.not_isGDDTypeSBBDStar_err2bDesignMatrix`,
    `Papers.arxiv_2308_16402.not_isSpanningDesignMatrix_err2cDesignMatrix`,
    `Papers.arxiv_2308_16402.not_isGDDTypeSBBD_err2cDesignMatrix`: explicit counterexamples for
    $\mu = \eta r b$, $\lambda_{12} = \eta \lambda b$, unequal part sizes $b_1 \ne b_2$, and the
    omitted spanning condition.

## Source correspondence

- `GDD-SBBD.tex` (`arXiv:2308.16402`, Section 5):
  - Partitioned incidence matrices & Property `\ref{HtH}`: `stackedIncidence`,
    `sum_transpose_mul_eq_of_isRLambdaDesign`.
  - Tile matrices & Equations `(\ref{eq: T2})`, `(\ref{eq:tile7})`:
    `sum_tileMatrix_transpose_mul_eq_of_isRLambdaDesign`.
  - Lemma `\ref{lem:tilepro3}`, Equations `(\ref{eq:tile8})` and `(\ref{eq:tile9})`:
    `part_tileMatrix_transpose_mul_shift`, `sum_part_tileMatrix_transpose_mul_add`.
  - Pasted design matrix Equations `(\ref{eq:tile11})`, `(\ref{eq:tile12})`: `decompPasteMatrix`,
    `decompPasteMatrix_submatrixX_transpose_mul_self`,
    `decompPasteMatrix_submatrixX_transpose_mul_of_ne`.
  - Section 5 `Theorem` (repaired): `decompPasteMatrix_card_rows`,
    `decompPasteMatrix_isGDDTypeSBBDStar_of_card_eq`,
    `decompPasteMatrix_transpose_mul_eq_kronecker_of_card_eq`,
    `decompPasteMatrix_isGDDTypeSBBD_of_card_eq`,
    `decompPasteMatrix_isGDDTypeSBBDStar_of_part_isRLambdaDesign`.
  - Decomposition remark (`B_{b+1} = V`): `appendFullBlock`, `appendFullBlock_isRLambdaDesign`.
  - Section 5 `Example`: `ex5H₁`, `ex5H₂`, `ex5D`, `ex5DesignMatrix`,
    `isRLambdaDesign_ex5Stacked`, `isDifferenceMatrix_ex5D`, `isGDDTypeSBBD_ex5DesignMatrix`,
    `ex5DesignMatrix_transpose_mul`.

## Formalization Notes

- **Section 5 `Theorem` (`GDD-SBBD.tex`, lines 766–777)**:
  1. When $b_i = b_0$ uniformly across all $m$ parts, the theorem states
     $(\mu, \lambda_{12}) = (\eta r b, \eta \lambda b)$ using $b = m b_0$, which is larger than
     the actual parameters $(\eta b_0 r, \eta b_0 \lambda)$ by a factor of $m$. On the paper's own
     Section 5 example (`ex5DesignMatrix`, where $b = 10, b_1 = b_2 = 5, r = 6, \lambda = 3,
     \eta = 1$), $\mu = 30 \ne 60$ and $\lambda_{12} = 15 \ne 30$, formalized in
     `not_isGDDTypeSBBDStar_ex5DesignMatrix_unnormalized`.
  2. When the part sizes $b_i$ are not uniform and the parts $H_i$ are only assumed to have
     constant column sums $r_i$ (not to be individual $(r_i, \lambda_i)$-designs), the diagonal
     submatrix $X_j^\top X_j = \sum_i \eta b_i H_i^\top H_i$ need not have constant off-diagonal
     entries. Partitioning the $(4, 2, 1)$-BIBD into $b_1 = 2$ ($r_1 = 1$) and $b_2 = 4$ ($r_2 = 2$)
     blocks with $(b_i, 2; 1)$-DMs gives `(X_0ᵀ * X_0) 0 1 = 2 ≠ 4 = (X_0ᵀ * X_0) 0 2`, formalized
     in `not_isGDDTypeSBBDStar_err2bDesignMatrix`.
  3. The theorem omits a spanning hypothesis: taking `ex5H₁`, `ex5H₂` together with the unshifted
     multiplication table $(i, j) \mapsto i \cdot j$ over $\mathbb{Z}/5\mathbb{Z}$ satisfies all
     stated hypotheses (even with uniform $b_0 = 5$), yet the all-zero first row of the difference
     matrix causes the first block to miss point `0` in every column group, formalized in
     `not_isSpanningDesignMatrix_err2cDesignMatrix`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2308_16402

/-! ### Partitioned Incidence Matrices, Tile Matrices, and Pasting -/

section PartitionedTiles

variable {ι V C : Type*} {E I : ι → Type*}

/-- Vertical stacking of partitioned incidence matrices `H i : Matrix (E i) V ℝ` into a single
matrix indexed by `Σ i : ι, E i`. -/
def stackedIncidence (H : ∀ i : ι, Matrix (E i) V ℝ) : Matrix (Σ i : ι, E i) V ℝ :=
  Matrix.of fun p v ↦ H p.1 p.2 v

/-- Definitional unfolding of `stackedIncidence`. -/
lemma stackedIncidence_def (H : ∀ i : ι, Matrix (E i) V ℝ) :
    stackedIncidence H = Matrix.of fun p v ↦ H p.1 p.2 v :=
  rfl

/-- Entrywise evaluation of `stackedIncidence`. -/
@[simp, grind =]
lemma stackedIncidence_apply (H : ∀ i : ι, Matrix (E i) V ℝ) (p : Σ i : ι, E i) (v : V) :
    stackedIncidence H p v = H p.1 p.2 v :=
  rfl

/-- `stackedIncidence H` is a $\{0, 1\}$-matrix whenever every part `H i` is a
$\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_stackedIncidence {H : ∀ i : ι, Matrix (E i) V ℝ}
    (hH : ∀ i : ι, AssociationScheme.IsZeroOneMatrix (H i)) :
    AssociationScheme.IsZeroOneMatrix (stackedIncidence H) :=
  fun p v ↦ hH p.1 p.2 v

/-- Every part `H i` is a $\{0, 1\}$-matrix whenever `stackedIncidence H` is a
$\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_part_of_stackedIncidence {H : ∀ i : ι, Matrix (E i) V ℝ}
    (hH : AssociationScheme.IsZeroOneMatrix (stackedIncidence H)) (i : ι) :
    AssociationScheme.IsZeroOneMatrix (H i) :=
  fun x v ↦ hH ⟨i, x⟩ v

/-- Design matrix obtained by pasting the tile matrices of `H i` onto `D i` for each part
`i : ι` and stacking the resulting blocks vertically. -/
def decompPasteMatrix [∀ i, Add (E i)] (H : ∀ i : ι, Matrix (E i) V ℝ)
    (D : ∀ i : ι, Matrix (I i) C (E i)) : Matrix (Σ i : ι, I i × E i) (C × V) ℝ :=
  Matrix.of fun p q ↦ Matrix.pasteTiles (H p.1) (D p.1) p.2 q

/-- Definitional unfolding of `decompPasteMatrix`. -/
lemma decompPasteMatrix_def [∀ i, Add (E i)] (H : ∀ i : ι, Matrix (E i) V ℝ)
    (D : ∀ i : ι, Matrix (I i) C (E i)) :
    decompPasteMatrix H D = Matrix.of fun p q ↦ Matrix.pasteTiles (H p.1) (D p.1) p.2 q :=
  rfl

/-- Entrywise evaluation of `decompPasteMatrix`. -/
@[simp, grind =]
lemma decompPasteMatrix_apply [∀ i, Add (E i)] (H : ∀ i : ι, Matrix (E i) V ℝ)
    (D : ∀ i : ι, Matrix (I i) C (E i)) (p : Σ i : ι, I i × E i) (q : C × V) :
    decompPasteMatrix H D p q = H p.1 (p.2.2 + D p.1 p.2.1 q.1) q.2 :=
  rfl

/-- Entrywise identity expressing `decompPasteMatrix H D` via `Matrix.pasteTiles`. -/
lemma decompPasteMatrix_apply_pasteTiles [∀ i, Add (E i)] (H : ∀ i : ι, Matrix (E i) V ℝ)
    (D : ∀ i : ι, Matrix (I i) C (E i)) (p : Σ i : ι, I i × E i) (q : C × V) :
    decompPasteMatrix H D p q = Matrix.pasteTiles (H p.1) (D p.1) p.2 q :=
  rfl

/-- `decompPasteMatrix H D` is a $\{0, 1\}$-matrix whenever every part `H i` is a
$\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_decompPasteMatrix [∀ i, Add (E i)] {H : ∀ i : ι, Matrix (E i) V ℝ}
    (hH : ∀ i : ι, AssociationScheme.IsZeroOneMatrix (H i))
    (D : ∀ i : ι, Matrix (I i) C (E i)) :
    AssociationScheme.IsZeroOneMatrix (decompPasteMatrix H D) :=
  fun p q ↦ hH p.1 (p.2.2 + D p.1 p.2.1 q.1) q.2

/-- If the stacked incidence matrix `stackedIncidence H` is an $(r, \lambda)$-design, then the
part Gram matrices sum to $r I_V + \lambda (J_V - I_V)$. -/
theorem sum_transpose_mul_eq_of_isRLambdaDesign [Fintype ι] [∀ i, Fintype (E i)] [DecidableEq V]
    {H : ∀ i : ι, Matrix (E i) V ℝ} {r lam : ℕ}
    (hH : BlockDesign.IsRLambdaDesign (stackedIncidence H) r lam) :
    ∑ i : ι, (H i)ᵀ * H i =
      (r : ℝ) • (1 : Matrix V V ℝ) + (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1) := by
  rw [stackedIncidence_def] at hH
  rw [hH.sum_transpose_mul_eq_sigma H]
  ext u v
  by_cases huv : u = v <;> simp [huv]

/-- Summing the Gram matrices of shifted tile matrices `Matrix.tileMatrix (H i) (y i)` over all
parts `i : ι` gives $r I_V + \lambda (J_V - I_V)$ when `stackedIncidence H` is an
$(r, \lambda)$-design. -/
theorem sum_tileMatrix_transpose_mul_eq_of_isRLambdaDesign [Fintype ι] [∀ i, Fintype (E i)]
    [∀ i, AddGroup (E i)] [DecidableEq V] {H : ∀ i : ι, Matrix (E i) V ℝ} {r lam : ℕ}
    (hH : BlockDesign.IsRLambdaDesign (stackedIncidence H) r lam) (y : ∀ i : ι, E i) :
    ∑ i : ι, (Matrix.tileMatrix (H i) (y i))ᵀ * Matrix.tileMatrix (H i) (y i) =
      (r : ℝ) • (1 : Matrix V V ℝ) + (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1) := by
  simp_rw [Matrix.tileMatrix_transpose_mul_self]
  exact sum_transpose_mul_eq_of_isRLambdaDesign hH

/-- Shift invariance of cross-Gram products for a part tile matrix over an abelian group $E_i$. -/
theorem part_tileMatrix_transpose_mul_shift [∀ i, Fintype (E i)] [∀ i, AddCommGroup (E i)]
    (H : ∀ i : ι, Matrix (E i) V ℝ) (i : ι) (x y d : E i) :
    (Matrix.tileMatrix (H i) x)ᵀ * Matrix.tileMatrix (H i) y =
      (Matrix.tileMatrix (H i) (x + d))ᵀ * Matrix.tileMatrix (H i) (y + d) :=
  Matrix.tileMatrix_transpose_mul_shift (H i) x y d

/-- Summing $(T_y^{(i)})^\top T_{y + z}^{(i)}$ over all shifts $z \in E_i$ yields $r_i^2 J_V$
whenever every column of $H_i$ sums to $r_i$. -/
theorem sum_part_tileMatrix_transpose_mul_add [∀ i, Fintype (E i)] [∀ i, AddGroup (E i)]
    {H : ∀ i : ι, Matrix (E i) V ℝ} {r_i : ι → ℕ} {i : ι}
    (hcol : ∀ v : V, ∑ x : E i, H i x v = (r_i i : ℝ)) (y : E i) :
    ∑ z : E i, (Matrix.tileMatrix (H i) y)ᵀ * Matrix.tileMatrix (H i) (y + z) =
      ((r_i i : ℝ) ^ 2) • AssociationScheme.allOnes V ℝ := by
  calc
    ∑ z : E i, (Matrix.tileMatrix (H i) y)ᵀ * Matrix.tileMatrix (H i) (y + z)
        = ∑ w : E i, (Matrix.tileMatrix (H i) y)ᵀ * Matrix.tileMatrix (H i) w :=
          Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ ↦ rfl
    _ = ((r_i i : ℝ) ^ 2) • AssociationScheme.allOnes V ℝ :=
        Matrix.sum_tileMatrix_transpose_mul hcol y

end PartitionedTiles

/-! ### Block-Gram Decomposition and Repaired Decomposition Theorems -/

section DecompositionTheorems

variable {ι V C : Type*} {E I : ι → Type*}

private lemma submatrixX_decompPasteMatrix_transpose_mul [Fintype ι] [∀ i, Fintype (E i)]
    [∀ i, Fintype (I i)] [∀ i, Add (E i)] (H : ∀ i : ι, Matrix (E i) V ℝ)
    (D : ∀ i : ι, Matrix (I i) C (E i)) (j₁ j₂ : C) :
    (submatrixX (decompPasteMatrix H D) j₁)ᵀ * submatrixX (decompPasteMatrix H D) j₂ =
      ∑ i : ι, (Matrix.pasteTilesColBlock (H i) (D i) j₁)ᵀ *
        Matrix.pasteTilesColBlock (H i) (D i) j₂ := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, submatrixX_apply,
    decompPasteMatrix_apply, Matrix.pasteTilesColBlock_apply, Fintype.sum_sigma,
    Fintype.sum_prod_type]

/-- Diagonal block Gram identity for `decompPasteMatrix H D`: for every column group $j \in C$,
$X_j^\top X_j = \sum_{i \in \iota} (\eta_i |E_i|) H_i^\top H_i$. -/
theorem decompPasteMatrix_submatrixX_transpose_mul_self [Fintype ι] [∀ i, Fintype (E i)]
    [∀ i, Fintype (I i)] [∀ i, AddGroup (E i)] {H : ∀ i : ι, Matrix (E i) V ℝ}
    {D : ∀ i : ι, Matrix (I i) C (E i)} {η : ι → ℕ}
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix (η i)) (j : C) :
    (submatrixX (decompPasteMatrix H D) j)ᵀ * submatrixX (decompPasteMatrix H D) j =
      ∑ i : ι, ((η i * Fintype.card (E i) : ℕ) : ℝ) • ((H i)ᵀ * H i) := by
  rw [submatrixX_decompPasteMatrix_transpose_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.pasteTilesColBlock_transpose_mul_self_eq, (hD i).card_rows]

/-- Off-diagonal block Gram identity for `decompPasteMatrix H D`: for distinct column groups
$j_1 \ne j_2$, $X_{j_1}^\top X_{j_2} = \bigl(\sum_{i \in \iota} \eta_i r_i^2\bigr) J_V$. -/
theorem decompPasteMatrix_submatrixX_transpose_mul_of_ne [Fintype ι] [∀ i, Fintype (E i)]
    [∀ i, Fintype (I i)] [∀ i, AddCommGroup (E i)] {H : ∀ i : ι, Matrix (E i) V ℝ}
    {D : ∀ i : ι, Matrix (I i) C (E i)} {η r_i : ι → ℕ}
    (hcol : ∀ i : ι, ∀ v : V, ∑ x : E i, H i x v = (r_i i : ℝ))
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix (η i)) {j₁ j₂ : C} (hj : j₁ ≠ j₂) :
    (submatrixX (decompPasteMatrix H D) j₁)ᵀ * submatrixX (decompPasteMatrix H D) j₂ =
      (∑ i : ι, (η i : ℝ) * (r_i i : ℝ) ^ 2) • AssociationScheme.allOnes V ℝ := by
  rw [submatrixX_decompPasteMatrix_transpose_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Matrix.pasteTilesColBlock_transpose_mul_of_ne_of_colSum (hcol i) (hD i) hj

/-- Row cardinality of `decompPasteMatrix H D` when each $D_i$ is a difference matrix of index
$\eta_i$: $\sum_{i \in \iota} |I_i| |E_i| = \sum_{i \in \iota} \eta_i |E_i|^2$. -/
theorem decompPasteMatrix_card_rows_general [Fintype ι] [∀ i, Fintype (E i)]
    [∀ i, Fintype (I i)] [∀ i, AddGroup (E i)] {D : ∀ i : ι, Matrix (I i) C (E i)}
    {η : ι → ℕ} (hD : ∀ i : ι, (D i).IsDifferenceMatrix (η i)) :
    Fintype.card (Σ i : ι, I i × E i) = ∑ i : ι, η i * Fintype.card (E i) ^ 2 := by
  simp only [Fintype.card_sigma, Fintype.card_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hD i).card_rows, mul_assoc, sq]

/-- Row cardinality of `decompPasteMatrix H D` for a uniform difference-matrix index $\eta$:
$\eta \sum_{i \in \iota} |E_i|^2$. -/
theorem decompPasteMatrix_card_rows [Fintype ι] [∀ i, Fintype (E i)] [∀ i, Fintype (I i)]
    [∀ i, AddGroup (E i)] {D : ∀ i : ι, Matrix (I i) C (E i)} {η : ℕ}
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix η) :
    Fintype.card (Σ i : ι, I i × E i) = η * ∑ i : ι, Fintype.card (E i) ^ 2 := by
  rw [decompPasteMatrix_card_rows_general hD, Finset.mul_sum]

/-- Uniform-part decomposition theorem for GDD-type $\mathrm{SBBD}^*$: if `stackedIncidence H`
is an $(r, \lambda)$-design, every part `H i` has constant column sum `r_i i` and uniform part
cardinality `Fintype.card (E i) = b₀`, and every `D i` is a difference matrix of index `η`, then
`decompPasteMatrix H D` satisfies `IsGDDTypeSBBDStar` with parameters
$(\eta b_0 r, \eta b_0 \lambda, \eta \sum_i r_i^2, \eta \sum_i r_i^2)$. -/
theorem decompPasteMatrix_isGDDTypeSBBDStar_of_card_eq [Fintype ι] [∀ i, Fintype (E i)]
    [∀ i, Fintype (I i)] [∀ i, AddCommGroup (E i)] {H : ∀ i : ι, Matrix (E i) V ℝ}
    {D : ∀ i : ι, Matrix (I i) C (E i)} {r lam b₀ η : ℕ} {r_i : ι → ℕ}
    (hH : BlockDesign.IsRLambdaDesign (stackedIncidence H) r lam)
    (hcol : ∀ i : ι, ∀ v : V, ∑ x : E i, H i x v = (r_i i : ℝ))
    (hb : ∀ i : ι, Fintype.card (E i) = b₀)
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix η) :
    IsGDDTypeSBBDStar (decompPasteMatrix H D)
      (η * b₀ * r) (η * b₀ * lam) (η * ∑ i : ι, r_i i ^ 2) (η * ∑ i : ι, r_i i ^ 2) := by
  classical
  have hzo : AssociationScheme.IsZeroOneMatrix (decompPasteMatrix H D) :=
    isZeroOneMatrix_decompPasteMatrix (isZeroOneMatrix_part_of_stackedIncidence hH.isZeroOne) D
  have hdiag : ∀ j : C,
      (submatrixX (decompPasteMatrix H D) j)ᵀ * submatrixX (decompPasteMatrix H D) j =
        ((η * b₀ : ℕ) : ℝ) •
          ((r : ℝ) • (1 : Matrix V V ℝ) + (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1)) := by
    intro j
    rw [decompPasteMatrix_submatrixX_transpose_mul_self hD j]
    simp_rw [hb, ← Finset.smul_sum, sum_transpose_mul_eq_of_isRLambdaDesign hH]
  refine ⟨⟨hzo, fun j v ↦ ?_, fun j u v huv ↦ ?_, fun j₁ j₂ hj v ↦ ?_,
    fun j₁ j₂ hj u v _ ↦ ?_⟩, rfl⟩
  · have hv := congr_fun (congr_fun (hdiag j) v) v
    simpa [Nat.cast_mul, mul_assoc] using hv
  · have huv' := congr_fun (congr_fun (hdiag j) u) v
    simpa [huv, Nat.cast_mul, mul_assoc] using huv'
  · have hoff := congr_fun (congr_fun
      (decompPasteMatrix_submatrixX_transpose_mul_of_ne hcol hD hj) v) v
    rw [hoff]
    simp [Finset.mul_sum]
  · have hoff := congr_fun (congr_fun
      (decompPasteMatrix_submatrixX_transpose_mul_of_ne hcol hD hj) u) v
    rw [hoff]
    simp [Finset.mul_sum]

/-- Kronecker-product formula for $(X^\top X)$ under the uniform-part construction
`decompPasteMatrix H D`. -/
theorem decompPasteMatrix_transpose_mul_eq_kronecker_of_card_eq [Fintype ι] [∀ i, Fintype (E i)]
    [∀ i, Fintype (I i)] [∀ i, AddCommGroup (E i)] [DecidableEq C] [DecidableEq V]
    {H : ∀ i : ι, Matrix (E i) V ℝ} {D : ∀ i : ι, Matrix (I i) C (E i)}
    {r lam b₀ η : ℕ} {r_i : ι → ℕ}
    (hH : BlockDesign.IsRLambdaDesign (stackedIncidence H) r lam)
    (hcol : ∀ i : ι, ∀ v : V, ∑ x : E i, H i x v = (r_i i : ℝ))
    (hb : ∀ i : ι, Fintype.card (E i) = b₀)
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix η) :
    (decompPasteMatrix H D)ᵀ * decompPasteMatrix H D =
      (1 : Matrix C C ℝ) ⊗ₖ
          ((((η * b₀ * r : ℕ) : ℝ) - ((η * b₀ * lam : ℕ) : ℝ)) • 1 +
            ((η * b₀ * lam : ℕ) : ℝ) • AssociationScheme.allOnes V ℝ) +
        (AssociationScheme.allOnes C ℝ - 1) ⊗ₖ
          (((η * ∑ i : ι, r_i i ^ 2 : ℕ) : ℝ) • AssociationScheme.allOnes V ℝ) :=
  (decompPasteMatrix_isGDDTypeSBBDStar_of_card_eq hH hcol hb hD).transpose_mul_eq_kronecker

/-- Spanning criterion for `decompPasteMatrix H D`: if every row of every part `H i` has at
least one nonzero entry and every row of `D i` takes strictly more than
`Fintype.card (E i) - r_i i` distinct values, then `decompPasteMatrix H D` satisfies
`IsSpanningDesignMatrix`. -/
theorem isSpanningDesignMatrix_decompPasteMatrix [Fintype C] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] [∀ i, AddGroup (E i)] {H : ∀ i : ι, Matrix (E i) V ℝ}
    {D : ∀ i : ι, Matrix (I i) C (E i)} {r_i : ι → ℕ}
    (hzo : ∀ i : ι, AssociationScheme.IsZeroOneMatrix (H i))
    (hcol : ∀ i : ι, ∀ v : V, ∑ x : E i, H i x v = (r_i i : ℝ))
    (hnonempty : ∀ i : ι, ∀ x : E i, ∃ v : V, H i x v ≠ 0)
    (hdistinct : ∀ i : ι, ∀ row : I i,
      Fintype.card (E i) - r_i i < (Finset.univ.image (D i row)).card) :
    IsSpanningDesignMatrix (decompPasteMatrix H D) := by
  rw [isSpanningDesignMatrix_iff]
  refine ⟨fun j p heq ↦ ?_, fun p v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hnonempty p.1 (p.2.2 + D p.1 p.2.1 j)
    have h0 := congr_fun heq v
    simp only [submatrixX_apply, decompPasteMatrix_apply, Pi.zero_apply] at h0
    exact hv h0
  · classical
    rcases p with ⟨i, row, x⟩
    let S : Finset (E i) := Finset.univ.image fun j : C ↦ x + D i row j
    let T : Finset (E i) := Finset.univ.filter fun y : E i ↦ H i y v = 1
    have hS_eq : S = (Finset.univ.image (D i row)).image (fun y ↦ x + y) := by
      rw [Finset.image_image]
      rfl
    have hS_card : S.card = (Finset.univ.image (D i row)).card := by
      rw [hS_eq, Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h]
    have hT_card : T.card = r_i i := by
      have hsum : ∑ y : E i, H i y v = (T.card : ℝ) := by
        calc
          ∑ y : E i, H i y v = ∑ y : E i, if H i y v = 1 then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun y _ ↦ by
              rcases hzo i y v with h | h <;> simp [h]
          _ = ∑ _y ∈ T, (1 : ℝ) := (Finset.sum_filter _ _).symm
          _ = (T.card : ℝ) := by simp
      exact Nat.cast_injective (hsum.symm.trans (hcol i v))
    have hlt : Fintype.card (E i) < S.card + T.card := by
      have hd := hdistinct i row
      rw [← hS_card, ← hT_card] at hd
      omega
    have hnon : (S ∩ T).Nonempty := by
      rw [← Finset.card_pos]
      have hsum_card := Finset.card_inter_add_card_union S T
      have hunion : (S ∪ T).card ≤ Fintype.card (E i) := Finset.card_le_univ _
      omega
    obtain ⟨y, hy⟩ := hnon
    obtain ⟨hyS, hyT⟩ := Finset.mem_inter.mp hy
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hyS
    have hHy : H i y v = 1 := (Finset.mem_filter.mp hyT).2
    have hnonneg : ∀ j : C, 0 ≤ H i (x + D i row j) v := fun j ↦ by
      rcases hzo i (x + D i row j) v with h0 | h1 <;> linarith
    have hge : (1 : ℝ) ≤ (∑ j : C, submatrixX (decompPasteMatrix H D) j) ⟨i, row, x⟩ v := by
      rw [Matrix.sum_apply]
      calc
        (1 : ℝ) = H i y v := hHy.symm
        _ = submatrixX (decompPasteMatrix H D) j₀ ⟨i, row, x⟩ v := by simp [hj₀]
        _ ≤ ∑ j : C, submatrixX (decompPasteMatrix H D) j ⟨i, row, x⟩ v :=
          Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀)
    linarith

/-- Uniform-part decomposition theorem for GDD-type $\mathrm{SBBD}$ under the two spanning
hypotheses: every row of each part `H i` is nonzero, and every row of each `D i` contains strictly
more than `Fintype.card (E i) - r_i i` distinct entries. -/
theorem decompPasteMatrix_isGDDTypeSBBD_of_card_eq [Fintype ι] [Fintype C] [∀ i, Fintype (E i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (E i)] [∀ i, AddCommGroup (E i)]
    {H : ∀ i : ι, Matrix (E i) V ℝ} {D : ∀ i : ι, Matrix (I i) C (E i)}
    {r lam b₀ η : ℕ} {r_i : ι → ℕ}
    (hH : BlockDesign.IsRLambdaDesign (stackedIncidence H) r lam)
    (hcol : ∀ i : ι, ∀ v : V, ∑ x : E i, H i x v = (r_i i : ℝ))
    (hb : ∀ i : ι, Fintype.card (E i) = b₀)
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix η)
    (hnonempty : ∀ i : ι, ∀ x : E i, ∃ v : V, H i x v ≠ 0)
    (hdistinct : ∀ i : ι, ∀ row : I i,
      Fintype.card (E i) - r_i i < (Finset.univ.image (D i row)).card) :
    IsGDDTypeSBBD (decompPasteMatrix H D)
      (η * b₀ * r) (η * b₀ * lam) (η * ∑ i : ι, r_i i ^ 2) (η * ∑ i : ι, r_i i ^ 2) :=
  ⟨⟨(decompPasteMatrix_isGDDTypeSBBDStar_of_card_eq hH hcol hb hD).1,
    isSpanningDesignMatrix_decompPasteMatrix
      (isZeroOneMatrix_part_of_stackedIncidence hH.isZeroOne) hcol hnonempty hdistinct⟩, rfl⟩

/-- Stacking individual $(r_i, \lambda_i)$-designs yields an
$(\sum_i r_i, \sum_i \lambda_i)$-design. -/
theorem isRLambdaDesign_stackedIncidence_of_parts [Fintype ι] [∀ i, Fintype (E i)]
    {H : ∀ i : ι, Matrix (E i) V ℝ} {r_i lam_i : ι → ℕ}
    (hH : ∀ i : ι, BlockDesign.IsRLambdaDesign (H i) (r_i i) (lam_i i)) :
    BlockDesign.IsRLambdaDesign (stackedIncidence H) (∑ i : ι, r_i i) (∑ i : ι, lam_i i) := by
  refine ⟨isZeroOneMatrix_stackedIncidence fun i ↦ (hH i).isZeroOne, fun v ↦ ?_,
    fun u v huv ↦ ?_⟩
  · rw [Fintype.sum_sigma]
    simp_rw [stackedIncidence_apply, (hH _).col_sum v, Nat.cast_sum]
  · rw [Matrix.mul_apply, Fintype.sum_sigma]
    have hpart : ∀ i : ι, ∑ x : E i,
        (stackedIncidence H)ᵀ u ⟨i, x⟩ * stackedIncidence H ⟨i, x⟩ v = (lam_i i : ℝ) := by
      intro i
      simpa [Matrix.mul_apply] using (hH i).transpose_mul_of_ne huv
    simp_rw [hpart, Nat.cast_sum]

/-- General per-part $(r_i, \lambda_i)$-design theorem allowing unequal part sizes $b_i$ and
unequal difference-matrix indices $\eta_i$: `decompPasteMatrix H D` is a GDD-type
$\mathrm{SBBD}^*$ with parameters
$(\sum_i \eta_i b_i r_i, \sum_i \eta_i b_i \lambda_i, \sum_i \eta_i r_i^2, \sum_i \eta_i r_i^2)$.
-/
theorem decompPasteMatrix_isGDDTypeSBBDStar_of_part_isRLambdaDesign [Fintype ι]
    [∀ i, Fintype (E i)] [∀ i, Fintype (I i)] [∀ i, AddCommGroup (E i)]
    {H : ∀ i : ι, Matrix (E i) V ℝ} {D : ∀ i : ι, Matrix (I i) C (E i)}
    {b_i r_i lam_i η : ι → ℕ}
    (hH : ∀ i : ι, BlockDesign.IsRLambdaDesign (H i) (r_i i) (lam_i i))
    (hb : ∀ i : ι, Fintype.card (E i) = b_i i)
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix (η i)) :
    IsGDDTypeSBBDStar (decompPasteMatrix H D)
      (∑ i : ι, η i * b_i i * r_i i) (∑ i : ι, η i * b_i i * lam_i i)
      (∑ i : ι, η i * r_i i ^ 2) (∑ i : ι, η i * r_i i ^ 2) := by
  have hzo : AssociationScheme.IsZeroOneMatrix (decompPasteMatrix H D) :=
    isZeroOneMatrix_decompPasteMatrix (fun i ↦ (hH i).isZeroOne) D
  refine ⟨⟨hzo, fun j v ↦ ?_, fun j u v huv ↦ ?_, fun j₁ j₂ hj v ↦ ?_,
    fun j₁ j₂ hj u v _ ↦ ?_⟩, rfl⟩
  · rw [decompPasteMatrix_submatrixX_transpose_mul_self hD j]
    simp [Matrix.sum_apply, hb, (hH _).transpose_mul_diag v, mul_assoc]
  · rw [decompPasteMatrix_submatrixX_transpose_mul_self hD j]
    simp [Matrix.sum_apply, hb, (hH _).transpose_mul_of_ne huv, mul_assoc]
  · rw [decompPasteMatrix_submatrixX_transpose_mul_of_ne (fun i ↦ (hH i).col_sum) hD hj]
    simp [Nat.cast_sum]
  · rw [decompPasteMatrix_submatrixX_transpose_mul_of_ne (fun i ↦ (hH i).col_sum) hD hj]
    simp [Nat.cast_sum]

/-- Spanning version of the general per-part $(r_i, \lambda_i)$-design theorem for possibly unequal
part sizes $b_i$ and indices $\eta_i$. -/
theorem decompPasteMatrix_isGDDTypeSBBD_of_part_isRLambdaDesign [Fintype ι] [Fintype C]
    [∀ i, Fintype (E i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (E i)]
    [∀ i, AddCommGroup (E i)] {H : ∀ i : ι, Matrix (E i) V ℝ} {D : ∀ i : ι, Matrix (I i) C (E i)}
    {b_i r_i lam_i η : ι → ℕ}
    (hH : ∀ i : ι, BlockDesign.IsRLambdaDesign (H i) (r_i i) (lam_i i))
    (hb : ∀ i : ι, Fintype.card (E i) = b_i i)
    (hD : ∀ i : ι, (D i).IsDifferenceMatrix (η i))
    (hnonempty : ∀ i : ι, ∀ x : E i, ∃ v : V, H i x v ≠ 0)
    (hdistinct : ∀ i : ι, ∀ row : I i,
      Fintype.card (E i) - r_i i < (Finset.univ.image (D i row)).card) :
    IsGDDTypeSBBD (decompPasteMatrix H D)
      (∑ i : ι, η i * b_i i * r_i i) (∑ i : ι, η i * b_i i * lam_i i)
      (∑ i : ι, η i * r_i i ^ 2) (∑ i : ι, η i * r_i i ^ 2) :=
  ⟨⟨(decompPasteMatrix_isGDDTypeSBBDStar_of_part_isRLambdaDesign hH hb hD).1,
    isSpanningDesignMatrix_decompPasteMatrix (fun i ↦ (hH i).isZeroOne)
      (fun i ↦ (hH i).col_sum) hnonempty hdistinct⟩, rfl⟩

/-- Append an all-ones block $V$ (indexed by `none : Option B`) to a block-by-point incidence
matrix `H : Matrix B V ℝ`. -/
def appendFullBlock {B V : Type*} (H : Matrix B V ℝ) : Matrix (Option B) V ℝ :=
  Matrix.of fun b v ↦ match b with
    | none => 1
    | some b₀ => H b₀ v

/-- Definitional unfolding of `appendFullBlock`. -/
lemma appendFullBlock_def {B V : Type*} (H : Matrix B V ℝ) :
    appendFullBlock H = Matrix.of fun b v ↦ match b with
      | none => 1
      | some b₀ => H b₀ v :=
  rfl

/-- Evaluation of `appendFullBlock H` on the appended full block `none`. -/
@[simp, grind =]
lemma appendFullBlock_apply_none {B V : Type*} (H : Matrix B V ℝ) (v : V) :
    appendFullBlock H none v = 1 :=
  rfl

/-- Evaluation of `appendFullBlock H` on an original block `some b`. -/
@[simp, grind =]
lemma appendFullBlock_apply_some {B V : Type*} (H : Matrix B V ℝ) (b : B) (v : V) :
    appendFullBlock H (some b) v = H b v :=
  rfl

/-- `appendFullBlock H` is a $\{0, 1\}$-matrix whenever `H` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_appendFullBlock {B V : Type*} {H : Matrix B V ℝ}
    (hH : AssociationScheme.IsZeroOneMatrix H) :
    AssociationScheme.IsZeroOneMatrix (appendFullBlock H) := fun b v ↦ by
  cases b with
  | none => exact Or.inr rfl
  | some b₀ => exact hH b₀ v

/-- Appending the full block $V$ to an $(r, \lambda)$-design produces an
$(r + 1, \lambda + 1)$-design on `Option B`. -/
theorem appendFullBlock_isRLambdaDesign {B V : Type*} [Fintype B] {H : Matrix B V ℝ}
    {r lam : ℕ} (hH : BlockDesign.IsRLambdaDesign H r lam) :
    BlockDesign.IsRLambdaDesign (appendFullBlock H) (r + 1) (lam + 1) := by
  refine ⟨isZeroOneMatrix_appendFullBlock hH.isZeroOne, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [Fintype.sum_option]
    simp [hH.col_sum v, add_comm]
  · rw [Matrix.mul_apply, Fintype.sum_option]
    have hmul : ∑ b : B, H b u * H b v = (lam : ℝ) := by
      simpa [Matrix.mul_apply] using hH.transpose_mul_of_ne huv
    simp [hmul, add_comm]

end DecompositionTheorems

/-! ### Section 5 Concrete Example (`5 × 5`, `50` Blocks) -/

section Section5Example

private def row5Bool (a₀ a₁ a₂ a₃ a₄ : ℕ) : Fin 5 → Bool
  | 0 => a₀ == 1 | 1 => a₁ == 1 | 2 => a₂ == 1 | 3 => a₃ == 1 | 4 => a₄ == 1

private def ex5H₁Bit : ZMod 5 → Fin 5 → Bool
  | ⟨0, _⟩ => row5Bool 0 0 1 1 1
  | ⟨1, _⟩ => row5Bool 1 0 0 1 1
  | ⟨2, _⟩ => row5Bool 0 1 1 1 0
  | ⟨3, _⟩ => row5Bool 1 1 0 0 1
  | ⟨4, _⟩ => row5Bool 1 1 1 0 0

private def ex5H₂Bit : ZMod 5 → Fin 5 → Bool
  | ⟨0, _⟩ => row5Bool 1 1 0 1 0
  | ⟨1, _⟩ => row5Bool 1 0 1 1 0
  | ⟨2, _⟩ => row5Bool 0 1 1 0 1
  | ⟨3, _⟩ => row5Bool 1 0 1 0 1
  | ⟨4, _⟩ => row5Bool 0 1 0 1 1

private lemma boolMatrix_isZeroOne {B V : Type*} (p : B → V → Bool) :
    AssociationScheme.IsZeroOneMatrix (Matrix.of fun b v ↦ if p b v then (1 : ℝ) else 0) :=
  fun b v ↦ by by_cases h : p b v <;> simp [h]

private lemma boolMatrix_col_sum {B V : Type*} [Fintype B] (p : B → V → Bool) (v : V) :
    ∑ b : B, (if p b v then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun b : B ↦ p b v = true).card : ℝ) := by
  classical
  simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma boolMatrix_transpose_mul_apply {B V : Type*} [Fintype B] (p : B → V → Bool)
    (u v : V) :
    ((Matrix.of fun b w ↦ if p b w then (1 : ℝ) else 0)ᵀ *
        Matrix.of fun b w ↦ if p b w then (1 : ℝ) else 0) u v =
      ((Finset.univ.filter fun b : B ↦ p b u = true ∧ p b v = true).card : ℝ) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ b : B,
      (Matrix.of fun b w ↦ if p b w then (1 : ℝ) else 0)ᵀ u b *
        (Matrix.of fun b w ↦ if p b w then (1 : ℝ) else 0) b v =
        if p b u = true ∧ p b v = true then (1 : ℝ) else 0 := fun b ↦ by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hu : p b u = true <;> by_cases hv : p b v = true <;> simp [hu, hv]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- First $5 \times 5$ incidence part $H_1$ of the $50$-block decomposition example. -/
def ex5H₁ : Matrix (ZMod 5) (Fin 5) ℝ :=
  let r (a₀ a₁ a₂ a₃ a₄ : ℝ) : Fin 5 → ℝ
    | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄
  Matrix.of fun i ↦ match (i : Fin 5) with
    | 0 => r 0 0 1 1 1
    | 1 => r 1 0 0 1 1
    | 2 => r 0 1 1 1 0
    | 3 => r 1 1 0 0 1
    | 4 => r 1 1 1 0 0

/-- Second $5 \times 5$ incidence part $H_2$ of the $50$-block decomposition example. -/
def ex5H₂ : Matrix (ZMod 5) (Fin 5) ℝ :=
  let r (a₀ a₁ a₂ a₃ a₄ : ℝ) : Fin 5 → ℝ
    | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄
  Matrix.of fun i ↦ match (i : Fin 5) with
    | 0 => r 1 1 0 1 0
    | 1 => r 1 0 1 1 0
    | 2 => r 0 1 1 0 1
    | 3 => r 1 0 1 0 1
    | 4 => r 0 1 0 1 1

private lemma ex5H₁_eq : ex5H₁ = Matrix.of fun i j ↦ if ex5H₁Bit i j then (1 : ℝ) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rfl

private lemma ex5H₂_eq : ex5H₂ = Matrix.of fun i j ↦ if ex5H₂Bit i j then (1 : ℝ) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rfl

/-- The $(5, 5; 1)$-difference matrix $D^{(1)} = D^{(2)}$ over $\mathbb{Z}/5\mathbb{Z}$ with
entries $D_{i, j} = i \cdot j + (0, 0, 1, 4, 3)_j$. -/
def ex5D : Matrix (ZMod 5) (Fin 5) (ZMod 5) :=
  Matrix.of fun i j ↦ i * (j.val : ZMod 5) + ![0, 0, 1, 4, 3] j

/-- Entrywise evaluation of `ex5D`. -/
@[simp, grind =]
lemma ex5D_apply (i : ZMod 5) (j : Fin 5) :
    ex5D i j = i * (j.val : ZMod 5) + ![0, 0, 1, 4, 3] j :=
  rfl

/-- The $50 \times 25$ design matrix built from `ex5H₁`, `ex5H₂`, and `ex5D`. -/
def ex5DesignMatrix : Matrix (Σ _ : Fin 2, ZMod 5 × ZMod 5) (Fin 5 × Fin 5) ℝ :=
  decompPasteMatrix ![ex5H₁, ex5H₂] ![ex5D, ex5D]

/-- Definitional unfolding of `ex5DesignMatrix`. -/
lemma ex5DesignMatrix_def :
    ex5DesignMatrix = decompPasteMatrix ![ex5H₁, ex5H₂] ![ex5D, ex5D] :=
  rfl

/-- Every column of `ex5H₁` sums to `3`. -/
lemma ex5H₁_col_sum (v : Fin 5) : ∑ x : ZMod 5, ex5H₁ x v = (3 : ℝ) := by
  rw [ex5H₁_eq]
  change ∑ x : ZMod 5, (if ex5H₁Bit x v then (1 : ℝ) else 0) = 3
  rw [boolMatrix_col_sum]
  have h : ∀ w : Fin 5, (Finset.univ.filter fun x : ZMod 5 ↦ ex5H₁Bit x w = true).card = 3 := by
    decide
  rw [h v]
  norm_num

/-- Every column of `ex5H₂` sums to `3`. -/
lemma ex5H₂_col_sum (v : Fin 5) : ∑ x : ZMod 5, ex5H₂ x v = (3 : ℝ) := by
  rw [ex5H₂_eq]
  change ∑ x : ZMod 5, (if ex5H₂Bit x v then (1 : ℝ) else 0) = 3
  rw [boolMatrix_col_sum]
  have h : ∀ w : Fin 5, (Finset.univ.filter fun x : ZMod 5 ↦ ex5H₂Bit x w = true).card = 3 := by
    decide
  rw [h v]
  norm_num

/-- Vertically stacking `ex5H₁` and `ex5H₂` forms a $(6, 3)$-design on `5` points and `10` blocks.
-/
theorem isRLambdaDesign_ex5Stacked :
    BlockDesign.IsRLambdaDesign (stackedIncidence ![ex5H₁, ex5H₂]) 6 3 := by
  refine ⟨isZeroOneMatrix_stackedIncidence ?_, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · intro i
    fin_cases i
    · rw [ex5H₁_eq]; exact boolMatrix_isZeroOne ex5H₁Bit
    · rw [ex5H₂_eq]; exact boolMatrix_isZeroOne ex5H₂Bit
  · rw [Fintype.sum_sigma, Fin.sum_univ_two]
    simp [ex5H₁_col_sum v, ex5H₂_col_sum v]
    norm_num
  · rw [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, stackedIncidence_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmul :
        (∑ x : ZMod 5, ex5H₁ x u * ex5H₁ x v) + ∑ x : ZMod 5, ex5H₂ x u * ex5H₂ x v =
          (ex5H₁ᵀ * ex5H₁) u v + (ex5H₂ᵀ * ex5H₂) u v := by
      simp [Matrix.mul_apply]
    rw [hmul, ex5H₁_eq, ex5H₂_eq, boolMatrix_transpose_mul_apply, boolMatrix_transpose_mul_apply]
    have hcount :
        (Finset.univ.filter fun x : ZMod 5 ↦
          ex5H₁Bit x u = true ∧ ex5H₁Bit x v = true).card +
        (Finset.univ.filter fun x : ZMod 5 ↦
          ex5H₂Bit x u = true ∧ ex5H₂Bit x v = true).card = 3 := by
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact absurd rfl huv
        | decide
    exact_mod_cast hcount

/-- `ex5D` is a $(5, 5; 1)$-difference matrix over $\mathbb{Z}/5\mathbb{Z}$, obtained from the
multiplication table of $\mathbb{Z}/5\mathbb{Z}$ by column shifts. -/
theorem isDifferenceMatrix_ex5D : ex5D.IsDifferenceMatrix 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul : (Matrix.of ((· * ·) : ZMod 5 → ZMod 5 → ZMod 5)).IsDifferenceMatrix 1 :=
    Matrix.isDifferenceMatrix_mul_of_divisionRing (ZMod 5)
  have hinj : Function.Injective (fun j : Fin 5 ↦ (j.val : ZMod 5)) := by
    decide
  have hsub := hmul.submatrix (Equiv.refl (ZMod 5)) hinj
  have hshift := hsub.add_colFun ![0, 0, 1, 4, 3]
  have heq : ex5D = Matrix.of fun i j ↦
      (Matrix.of ((· * ·) : ZMod 5 → ZMod 5 → ZMod 5)).submatrix
        (Equiv.refl (ZMod 5)) (fun j : Fin 5 ↦ (j.val : ZMod 5)) i j +
        ![0, 0, 1, 4, 3] j := by
    ext i j
    rfl
  rw [heq]
  exact hshift

/-- `ex5DesignMatrix` has `50` rows. -/
lemma ex5DesignMatrix_card_rows : Fintype.card (Σ _ : Fin 2, ZMod 5 × ZMod 5) = 50 := by
  have hD : ∀ i : Fin 2, (![ex5D, ex5D] i).IsDifferenceMatrix 1 := fun i ↦ by
    fin_cases i <;> exact isDifferenceMatrix_ex5D
  rw [decompPasteMatrix_card_rows hD]
  decide

/-- `ex5DesignMatrix` is a GDD-type $\mathrm{SBBD}(5, 5, 50; (30, 15, 18, 18))$. -/
theorem isGDDTypeSBBD_ex5DesignMatrix : IsGDDTypeSBBD ex5DesignMatrix 30 15 18 18 := by
  have hcol : ∀ i : Fin 2, ∀ v : Fin 5, ∑ x : ZMod 5, ![ex5H₁, ex5H₂] i x v = ((fun _ ↦ 3) i : ℝ) :=
    fun i v ↦ by fin_cases i <;> [exact ex5H₁_col_sum v; exact ex5H₂_col_sum v]
  have hD : ∀ i : Fin 2, (![ex5D, ex5D] i).IsDifferenceMatrix 1 := fun i ↦ by
    fin_cases i <;> exact isDifferenceMatrix_ex5D
  have hnon₁ : ∀ x : ZMod 5, ∃ v : Fin 5, ex5H₁ x v ≠ 0 := fun x ↦ by
    have h : ∀ x : ZMod 5, ∃ v : Fin 5, ex5H₁Bit x v = true := by decide
    obtain ⟨v, hv⟩ := h x
    exact ⟨v, by rw [ex5H₁_eq]; simp [hv, Matrix.of_apply]⟩
  have hnon₂ : ∀ x : ZMod 5, ∃ v : Fin 5, ex5H₂ x v ≠ 0 := fun x ↦ by
    have h : ∀ x : ZMod 5, ∃ v : Fin 5, ex5H₂Bit x v = true := by decide
    obtain ⟨v, hv⟩ := h x
    exact ⟨v, by rw [ex5H₂_eq]; simp [hv, Matrix.of_apply]⟩
  have hnonempty : ∀ i : Fin 2, ∀ x : ZMod 5, ∃ v : Fin 5, ![ex5H₁, ex5H₂] i x v ≠ 0 :=
    fun i x ↦ by fin_cases i <;> [exact hnon₁ x; exact hnon₂ x]
  have hdist : ∀ row : ZMod 5,
      Fintype.card (ZMod 5) - 3 < (Finset.univ.image (ex5D row)).card := by
    decide
  have hdistinct : ∀ i : Fin 2, ∀ row : ZMod 5,
      Fintype.card (ZMod 5) - (fun _ ↦ 3) i < (Finset.univ.image (![ex5D, ex5D] i row)).card :=
    fun i row ↦ by fin_cases i <;> exact hdist row
  have hres := decompPasteMatrix_isGDDTypeSBBD_of_card_eq isRLambdaDesign_ex5Stacked hcol
    (fun _ ↦ ZMod.card 5) hD hnonempty hdistinct
  simpa [ex5DesignMatrix_def] using hres

/-- Exact Kronecker formula for the information matrix of `ex5DesignMatrix`:
$X^\top X = I_5 \otimes (15 I_5 + 15 J_5) + (J_5 - I_5) \otimes (18 J_5)$. -/
theorem ex5DesignMatrix_transpose_mul :
    ex5DesignMatrixᵀ * ex5DesignMatrix =
      (1 : Matrix (Fin 5) (Fin 5) ℝ) ⊗ₖ
          ((15 : ℝ) • 1 + (15 : ℝ) • AssociationScheme.allOnes (Fin 5) ℝ) +
        (AssociationScheme.allOnes (Fin 5) ℝ - 1) ⊗ₖ
          ((18 : ℝ) • AssociationScheme.allOnes (Fin 5) ℝ) := by
  have hk := isGDDTypeSBBD_ex5DesignMatrix.1.1.transpose_mul_eq_kronecker
  rw [hk]
  norm_num

end Section5Example

/-! ### Erratum 2 Disproofs for the Section 5 Theorem -/

section Erratum2Disproofs

/-- On `ex5DesignMatrix`, the unnormalized parameter $\mu = \eta r b = 60$ fails for every
$(\lambda_{12}, \lambda_{21}, \lambda_{22})$. -/
theorem not_isGDDTypeSBBDStar_ex5DesignMatrix_mu_60 (lam12 lam21 lam22 : ℕ) :
    ¬ IsGDDTypeSBBDStar ex5DesignMatrix 60 lam12 lam21 lam22 := by
  intro h
  have h1 : ((submatrixX ex5DesignMatrix 0)ᵀ * submatrixX ex5DesignMatrix 0) 0 0 = (30 : ℝ) := by
    simpa using isGDDTypeSBBD_ex5DesignMatrix.1.1.2.1 0 0
  have h2 : ((submatrixX ex5DesignMatrix 0)ᵀ * submatrixX ex5DesignMatrix 0) 0 0 = (60 : ℝ) := by
    simpa using h.1.2.1 0 0
  linarith

/-- On `ex5DesignMatrix`, the unnormalized parameter $\lambda_{12} = \eta \lambda b = 30$ fails for
every $(\mu, \lambda_{21}, \lambda_{22})$. -/
theorem not_isGDDTypeSBBDStar_ex5DesignMatrix_lam12_30 (mu lam21 lam22 : ℕ) :
    ¬ IsGDDTypeSBBDStar ex5DesignMatrix mu 30 lam21 lam22 := by
  intro h
  have h1 : ((submatrixX ex5DesignMatrix 0)ᵀ * submatrixX ex5DesignMatrix 0) 0 1 = (15 : ℝ) := by
    simpa using isGDDTypeSBBD_ex5DesignMatrix.1.1.2.2.1 0 0 1 (by decide)
  have h2 : ((submatrixX ex5DesignMatrix 0)ᵀ * submatrixX ex5DesignMatrix 0) 0 1 = (30 : ℝ) := by
    simpa using h.1.2.2.1 0 0 1 (by decide)
  linarith

/-- On `ex5DesignMatrix` ($b = 10, r = 6, \lambda = 3, \eta = 1$), the unnormalized parameter
tuple $(\eta r b, \eta \lambda b, \eta \sum_i r_i^2, \eta \sum_i r_i^2) = (60, 30, 18, 18)$ fails.
-/
theorem not_isGDDTypeSBBDStar_ex5DesignMatrix_unnormalized :
    ¬ IsGDDTypeSBBDStar ex5DesignMatrix 60 30 18 18 :=
  not_isGDDTypeSBBDStar_ex5DesignMatrix_mu_60 30 18 18

private lemma isDifferenceMatrix_twoColDM (G : Type*) [Fintype G] [AddGroup G] :
    (Matrix.of fun (i : G) (j : Fin 2) ↦ if j = 0 then (0 : G) else i).IsDifferenceMatrix 1 := by
  classical
  rw [Matrix.isDifferenceMatrix_iff]
  refine ⟨(one_mul _).symm, fun j₁ j₂ hj d ↦ ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp
  · exact absurd rfl hj
  · rw [Finset.card_eq_one]
    refine ⟨-d, ?_⟩
    ext i
    simp [neg_eq_iff_eq_neg]
  · rw [Finset.card_eq_one]
    refine ⟨d, ?_⟩
    ext i
    simp
  · exact absurd rfl hj

/-- Two-part block-index family of sizes $b_1 = 2$ and $b_2 = 4$ partitioning the $(4, 2, 1)$-BIBD.
-/
def err2bE : Fin 2 → Type
  | ⟨0, _⟩ => ZMod 2
  | ⟨1, _⟩ => ZMod 4

/-- `Fintype` instance on `err2bE i`. -/
instance instFintypeErr2bE (i : Fin 2) : Fintype (err2bE i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (ZMod 2))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (ZMod 4))

/-- `AddCommGroup` instance on `err2bE i`. -/
instance instAddCommGroupErr2bE (i : Fin 2) : AddCommGroup (err2bE i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (ZMod 2))
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup (ZMod 4))

/-- `DecidableEq` instance on `err2bE i`. -/
instance instDecidableEqErr2bE (i : Fin 2) : DecidableEq (err2bE i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (ZMod 2))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (ZMod 4))

private def row4Bool (a₀ a₁ a₂ a₃ : ℕ) : Fin 4 → Bool
  | 0 => a₀ == 1 | 1 => a₁ == 1 | 2 => a₂ == 1 | 3 => a₃ == 1

private def err2bH₁Bit : ZMod 2 → Fin 4 → Bool
  | ⟨0, _⟩ => row4Bool 1 1 0 0
  | ⟨1, _⟩ => row4Bool 0 0 1 1

private def err2bH₂Bit : ZMod 4 → Fin 4 → Bool
  | ⟨0, _⟩ => row4Bool 1 0 1 0
  | ⟨1, _⟩ => row4Bool 1 0 0 1
  | ⟨2, _⟩ => row4Bool 0 1 1 0
  | ⟨3, _⟩ => row4Bool 0 1 0 1

/-- First part `H₁` (blocks `{0, 1}` and `{2, 3}`, $b_1 = 2, r_1 = 1$) of the $(4, 2, 1)$-BIBD
partition. -/
def err2bH₁ : Matrix (ZMod 2) (Fin 4) ℝ :=
  let r (a₀ a₁ a₂ a₃ : ℝ) : Fin 4 → ℝ
    | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
  Matrix.of fun i ↦ match (i : Fin 2) with
    | 0 => r 1 1 0 0
    | 1 => r 0 0 1 1

/-- Second part `H₂` (blocks `{0, 2}, {0, 3}, {1, 2}, {1, 3}`, $b_2 = 4, r_2 = 2$) of the
$(4, 2, 1)$-BIBD partition. -/
def err2bH₂ : Matrix (ZMod 4) (Fin 4) ℝ :=
  let r (a₀ a₁ a₂ a₃ : ℝ) : Fin 4 → ℝ
    | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
  Matrix.of fun i ↦ match (i : Fin 4) with
    | 0 => r 1 0 1 0
    | 1 => r 1 0 0 1
    | 2 => r 0 1 1 0
    | 3 => r 0 1 0 1

private lemma err2bH₁_eq :
    err2bH₁ = Matrix.of fun i j ↦ if err2bH₁Bit i j then (1 : ℝ) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rfl

private lemma err2bH₂_eq :
    err2bH₂ = Matrix.of fun i j ↦ if err2bH₂Bit i j then (1 : ℝ) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rfl

/-- Partitioned incidence family `H` of the $(4, 2, 1)$-BIBD into $b_1 = 2$ and $b_2 = 4$ blocks.
-/
def err2bH : ∀ i : Fin 2, Matrix (err2bE i) (Fin 4) ℝ
  | ⟨0, _⟩ => err2bH₁
  | ⟨1, _⟩ => err2bH₂

/-- Difference matrices $D^{(1)}$ (order $2 \times 2$) and $D^{(2)}$ (order $4 \times 2$) of
index $\eta = 1$ over `ZMod 2` and `ZMod 4`. -/
def err2bD (i : Fin 2) : Matrix (err2bE i) (Fin 2) (err2bE i) :=
  Matrix.of fun r j ↦ if j = 0 then 0 else r

/-- Pasted design matrix for the unequal-part $(4, 2, 1)$-BIBD counterexample. -/
def err2bDesignMatrix :
    Matrix (Σ i : Fin 2, err2bE i × err2bE i) (Fin 2 × Fin 4) ℝ :=
  decompPasteMatrix err2bH err2bD

/-- Definitional unfolding of `err2bDesignMatrix`. -/
lemma err2bDesignMatrix_def : err2bDesignMatrix = decompPasteMatrix err2bH err2bD := rfl

/-- Every column of `err2bH₁` sums to `1`, and every column of `err2bH₂` sums to `2`. -/
lemma err2bH_col_sum (i : Fin 2) (v : Fin 4) :
    ∑ x : err2bE i, err2bH i x v = (![1, 2] i : ℝ) := by
  fin_cases i
  · change ∑ x : ZMod 2, err2bH₁ x v = 1
    rw [err2bH₁_eq]
    change ∑ x : ZMod 2, (if err2bH₁Bit x v then (1 : ℝ) else 0) = 1
    rw [boolMatrix_col_sum]
    have h : ∀ w : Fin 4, (Finset.univ.filter fun x : ZMod 2 ↦ err2bH₁Bit x w = true).card = 1 :=
      by decide
    rw [h v]
    norm_num
  · change ∑ x : ZMod 4, err2bH₂ x v = 2
    rw [err2bH₂_eq]
    change ∑ x : ZMod 4, (if err2bH₂Bit x v then (1 : ℝ) else 0) = 2
    rw [boolMatrix_col_sum]
    have h : ∀ w : Fin 4, (Finset.univ.filter fun x : ZMod 4 ↦ err2bH₂Bit x w = true).card = 2 :=
      by decide
    rw [h v]
    norm_num

/-- Stacking `err2bH₁` and `err2bH₂` gives the $(3, 1)$-design of the $(4, 2, 1)$-BIBD. -/
theorem isRLambdaDesign_err2bStacked :
    BlockDesign.IsRLambdaDesign (stackedIncidence err2bH) 3 1 := by
  refine ⟨isZeroOneMatrix_stackedIncidence ?_, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · intro i
    fin_cases i
    · change AssociationScheme.IsZeroOneMatrix err2bH₁
      rw [err2bH₁_eq]
      exact boolMatrix_isZeroOne err2bH₁Bit
    · change AssociationScheme.IsZeroOneMatrix err2bH₂
      rw [err2bH₂_eq]
      exact boolMatrix_isZeroOne err2bH₂Bit
  · rw [Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [stackedIncidence_apply, err2bH_col_sum]
    norm_num
  · rw [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    have hmul₀ :
        (∑ x : err2bE 0, (stackedIncidence err2bH)ᵀ u ⟨0, x⟩ *
            stackedIncidence err2bH ⟨0, x⟩ v) = (err2bH₁ᵀ * err2bH₁) u v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, stackedIncidence_apply, err2bH]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    have hmul₁ :
        (∑ x : err2bE 1, (stackedIncidence err2bH)ᵀ u ⟨1, x⟩ *
            stackedIncidence err2bH ⟨1, x⟩ v) = (err2bH₂ᵀ * err2bH₂) u v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, stackedIncidence_apply, err2bH]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    rw [hmul₀, hmul₁, err2bH₁_eq, err2bH₂_eq, boolMatrix_transpose_mul_apply,
      boolMatrix_transpose_mul_apply]
    have hcount :
        (Finset.univ.filter fun x : ZMod 2 ↦
          err2bH₁Bit x u = true ∧ err2bH₁Bit x v = true).card +
        (Finset.univ.filter fun x : ZMod 4 ↦
          err2bH₂Bit x u = true ∧ err2bH₂Bit x v = true).card = 1 := by
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact absurd rfl huv
        | decide
    exact_mod_cast hcount

/-- Both `err2bD 0` and `err2bD 1` are difference matrices of index `1`. -/
theorem isDifferenceMatrix_err2bD (i : Fin 2) : (err2bD i).IsDifferenceMatrix 1 :=
  isDifferenceMatrix_twoColDM (err2bE i)

/-- In `err2bDesignMatrix`, the $(0, 1)$ off-diagonal entry of $X_0^\top X_0$ equals `2`. -/
lemma err2bDesignMatrix_submatrixX_zero_01 :
    ((submatrixX err2bDesignMatrix 0)ᵀ * submatrixX err2bDesignMatrix 0) 0 1 = 2 := by
  rw [err2bDesignMatrix_def,
    decompPasteMatrix_submatrixX_transpose_mul_self isDifferenceMatrix_err2bD 0]
  rw [Fin.sum_univ_two]
  have h1 : ((err2bH 0)ᵀ * err2bH 0) 0 1 = 1 := by
    change (err2bH₁ᵀ * err2bH₁) 0 1 = 1
    rw [err2bH₁_eq, boolMatrix_transpose_mul_apply]
    norm_cast
  have h2 : ((err2bH 1)ᵀ * err2bH 1) 0 1 = 0 := by
    change (err2bH₂ᵀ * err2bH₂) 0 1 = 0
    rw [err2bH₂_eq, boolMatrix_transpose_mul_apply]
    norm_cast
  have hc0 : Fintype.card (err2bE 0) = 2 := ZMod.card 2
  have hc1 : Fintype.card (err2bE 1) = 4 := ZMod.card 4
  simp [Matrix.add_apply, Matrix.smul_apply, hc0, hc1, h1, h2]

/-- In `err2bDesignMatrix`, the $(0, 2)$ off-diagonal entry of $X_0^\top X_0$ equals `4`. -/
lemma err2bDesignMatrix_submatrixX_zero_02 :
    ((submatrixX err2bDesignMatrix 0)ᵀ * submatrixX err2bDesignMatrix 0) 0 2 = 4 := by
  rw [err2bDesignMatrix_def,
    decompPasteMatrix_submatrixX_transpose_mul_self isDifferenceMatrix_err2bD 0]
  rw [Fin.sum_univ_two]
  have h1 : ((err2bH 0)ᵀ * err2bH 0) 0 2 = 0 := by
    change (err2bH₁ᵀ * err2bH₁) 0 2 = 0
    rw [err2bH₁_eq, boolMatrix_transpose_mul_apply]
    norm_cast
  have h2 : ((err2bH 1)ᵀ * err2bH 1) 0 2 = 1 := by
    change (err2bH₂ᵀ * err2bH₂) 0 2 = 1
    rw [err2bH₂_eq, boolMatrix_transpose_mul_apply]
    norm_cast
  have hc0 : Fintype.card (err2bE 0) = 2 := ZMod.card 2
  have hc1 : Fintype.card (err2bE 1) = 4 := ZMod.card 4
  simp [Matrix.add_apply, Matrix.smul_apply, hc0, hc1, h1, h2]

/-- When $b_1 \ne b_2$ ($b_1 = 2, b_2 = 4$), `err2bDesignMatrix` satisfies all partition and
difference-matrix hypotheses, yet fails `IsGDDTypeSBBDStar` for every choice of parameters because
`(X_0ᵀ * X_0) 0 1 = 2 ≠ 4 = (X_0ᵀ * X_0) 0 2`. -/
theorem not_isGDDTypeSBBDStar_err2bDesignMatrix (mu lam12 lam21 lam22 : ℕ) :
    ¬ IsGDDTypeSBBDStar err2bDesignMatrix mu lam12 lam21 lam22 := by
  intro h
  have h01 := h.1.2.2.1 0 0 1 (by decide)
  have h02 := h.1.2.2.1 0 0 2 (by decide)
  rw [err2bDesignMatrix_submatrixX_zero_01] at h01
  rw [err2bDesignMatrix_submatrixX_zero_02] at h02
  linarith

/-- Unshifted multiplication table $(i, j) \mapsto i \cdot j$ over $\mathbb{Z}/5\mathbb{Z}$. -/
def err2cD : Matrix (ZMod 5) (ZMod 5) (ZMod 5) := Matrix.of (· * ·)

/-- Entrywise evaluation of `err2cD`. -/
@[simp, grind =]
lemma err2cD_apply (i j : ZMod 5) : err2cD i j = i * j := rfl

/-- Design matrix obtained from `ex5H₁`, `ex5H₂`, and the unshifted multiplication table `err2cD`.
-/
def err2cDesignMatrix : Matrix (Σ _ : Fin 2, ZMod 5 × ZMod 5) (ZMod 5 × Fin 5) ℝ :=
  decompPasteMatrix ![ex5H₁, ex5H₂] ![err2cD, err2cD]

/-- Definitional unfolding of `err2cDesignMatrix`. -/
lemma err2cDesignMatrix_def :
    err2cDesignMatrix = decompPasteMatrix ![ex5H₁, ex5H₂] ![err2cD, err2cD] :=
  rfl

/-- `err2cD` is a $(5, 5; 1)$-difference matrix over $\mathbb{Z}/5\mathbb{Z}$. -/
theorem isDifferenceMatrix_err2cD : err2cD.IsDifferenceMatrix 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact Matrix.isDifferenceMatrix_mul_of_divisionRing (ZMod 5)

/-- `err2cDesignMatrix` satisfies all explicit hypotheses of the uniform-part construction and
therefore forms a GDD-type $\mathrm{SBBD}^*(5, 5, 50; (30, 15, 18, 18))$. -/
theorem isGDDTypeSBBDStar_err2cDesignMatrix :
    IsGDDTypeSBBDStar err2cDesignMatrix 30 15 18 18 := by
  have hcol : ∀ i : Fin 2, ∀ v : Fin 5, ∑ x : ZMod 5, ![ex5H₁, ex5H₂] i x v = ((fun _ ↦ 3) i : ℝ) :=
    fun i v ↦ by fin_cases i <;> [exact ex5H₁_col_sum v; exact ex5H₂_col_sum v]
  have hD : ∀ i : Fin 2, (![err2cD, err2cD] i).IsDifferenceMatrix 1 := fun i ↦ by
    fin_cases i <;> exact isDifferenceMatrix_err2cD
  simpa [err2cDesignMatrix_def] using
    decompPasteMatrix_isGDDTypeSBBDStar_of_card_eq isRLambdaDesign_ex5Stacked hcol
      (fun _ ↦ ZMod.card 5) hD

/-- `err2cDesignMatrix` violates the spanning condition because the all-zero row `0` of `err2cD`
replicates row `0` of `ex5H₁` across all five column groups, missing point `0`. -/
theorem not_isSpanningDesignMatrix_err2cDesignMatrix :
    ¬ IsSpanningDesignMatrix err2cDesignMatrix := by
  intro ⟨_, hsum⟩
  have h0 := hsum ⟨0, (0, 0)⟩ 0
  have hzero : (∑ j : ZMod 5, submatrixX err2cDesignMatrix j) ⟨0, (0, 0)⟩ 0 = 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [err2cDesignMatrix_def, ex5H₁]
  exact h0 hzero

/-- `err2cDesignMatrix` is not a GDD-type $\mathrm{SBBD}$ for any parameters. -/
theorem not_isGDDTypeSBBD_err2cDesignMatrix (mu lam12 lam21 lam22 : ℕ) :
    ¬ IsGDDTypeSBBD err2cDesignMatrix mu lam12 lam21 lam22 := by
  intro h
  exact not_isSpanningDesignMatrix_err2cDesignMatrix h.1.2

end Erratum2Disproofs

end Papers.arxiv_2308_16402
