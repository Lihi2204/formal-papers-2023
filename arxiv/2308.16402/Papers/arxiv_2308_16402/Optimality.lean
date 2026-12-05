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

public import PaperLib.Combinatorics.BlockDesign.GeometricGDD
public import PaperLib.Combinatorics.BlockDesign.GroupDivisibleOptimality
public import Papers.arxiv_2308_16402.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Design, Takeuchi E-Optimality, and Geometric GDD Constructions

Formalization of Section 6 (*Optimal design and existence*) of Shoko Chisaki, Ryoh Fuji-Hara,
and Nobuko Miyamoto, *"GDD type Spanning Bipartite Block Designs"* (`arXiv:2308.16402`):
contrast-subspace spectra of reduced information ($C$-) matrices, Takeuchi's E-optimality theorem
for group divisible designs with $\lambda_2 = \lambda_1 + 1$, its repaired formulation for
equiblock-sized GDD-type $\mathrm{SBBD}^*$ matrices, geometric GDD constructions from BIBD
partitions, projective spreads, affine parallel $t$-flats, and finite-field orthogonal arrays,
complementary GDDs, and the affine hyperplane parallel-class construction in $\mathrm{AG}(n, q)$.

## Main declarations

- **Contrast spectra and Takeuchi E-optimality**:
  - `Papers.arxiv_2308_16402.gdd_contrastMinEigenvalue_cMatrix`,
    `Papers.arxiv_2308_16402.takeuchi_gdd_eOptimal_cMatrix`: exact minimum contrast eigenvalue
    $\bigl(r(k - 1) + \lambda_1\bigr) / k$ of a GDD and Takeuchi's 1961 E-optimality theorem for
    equiblock-sized competitors of block size $k \ge 2$.
  - `Papers.arxiv_2308_16402.isGroupDivisibleDesign_of_isGDDTypeSBBDStar`,
    `Papers.arxiv_2308_16402.isGDDTypeSBBDStar_contrastMinEigenvalue_cMatrix`,
    `Papers.arxiv_2308_16402.isGDDTypeSBBDStar_eOptimal_cMatrix`: repaired Takeuchi E-optimality
    theorem for equiblock-sized GDD-type $\mathrm{SBBD}^*$ matrices with $v_1 \ge 1$,
    $v_2 \ge 2$, $k \ge 2$, and $\lambda_2 = \lambda_1 + 1$.
  - `Papers.arxiv_2308_16402.contrastMinEigenvalue_cMatrix_ex2DesignMatrix`,
    `Papers.arxiv_2308_16402.ex2DesignMatrix_eOptimal_cMatrix`: concrete E-optimality of
    `ex2DesignMatrix` in $\Omega_{9, 9, 6}$ with $\lambda_{\min}^{\mathrm{contrast}}(C) = 11/2$.
- **Erratum 3 disproofs (`Xᵀ X` eigenvalues and non-constant block sizes)**:
  - `Papers.arxiv_2308_16402.contrastMinEigenvalue_ex2DesignMatrix_transpose_mul`,
    `Papers.arxiv_2308_16402.ex6CircMatrix`,
    `Papers.arxiv_2308_16402.contrastMinEigenvalue_ex6CircMatrix_transpose_mul_ge`,
    `Papers.arxiv_2308_16402.ex6CircMatrix_transpose_mul_gt_ex2DesignMatrix`,
    `Papers.arxiv_2308_16402.contrastMinEigenvalue_cMatrix_ex6CircMatrix_lt`: $9 \times 9$
    circulant counterexample showing Takeuchi optimality fails under raw $X^\top X$ contrast
    eigenvalues ($0 < 9/61$) while holding under `cMatrix` ($43/8 < 11/2$).
  - `Papers.arxiv_2308_16402.exists_eigenvalue_two_kTwoTwoIncidence`,
    `Papers.arxiv_2308_16402.disjointPairsFour`,
    `Papers.arxiv_2308_16402.disjointPairsFour_pos_eigenvalue_eq_four`,
    `Papers.arxiv_2308_16402.disjointPairsFour_hermitian_pos_eigenvalue_eq_four`,
    `Papers.arxiv_2308_16402.contrastMinEigenvalue_cMatrix_disjointPairsFour_lt`: $4 \times 4$
    counterexample showing Takeuchi optimality also fails for the smallest strictly positive
    eigenvalue of $X^\top X$ ($2 < 4$), whereas `cMatrix` favors `kTwoTwoIncidenceᵀ` ($0 < 1$).
  - `Papers.arxiv_2308_16402.unequalBlocksFour`,
    `Papers.arxiv_2308_16402.unequalBlocksFour_beats_kTwoTwoIncidence`,
    `Papers.arxiv_2308_16402.ex6UnequalSBBD`,
    `Papers.arxiv_2308_16402.isGDDTypeSBBDStar_ex6UnequalSBBD`,
    `Papers.arxiv_2308_16402.unequalBlocksSix`,
    `Papers.arxiv_2308_16402.unequalBlocksSix_beats_ex6UnequalSBBD`: counterexamples showing
    E-optimality fails for both `cMatrix` and `genCMatrix` when constant block size $k$ is omitted
    from the competitor class $\Omega$ or from $\mathrm{SBBD}^*$.
- **Geometric constructions, complements, and $\mathrm{AG}(n, q)$ hyperplanes**:
  - `Papers.arxiv_2308_16402.isGDD_of_bibdPartition`,
    `Papers.arxiv_2308_16402.pg_lines_isBIBD`,
    `Papers.arxiv_2308_16402.pg_isSpread_iff_dvd`,
    `Papers.arxiv_2308_16402.exists_gdd_pgSpread`,
    `Papers.arxiv_2308_16402.ag_lines_isBIBD`,
    `Papers.arxiv_2308_16402.exists_gdd_agParallel`,
    `Papers.arxiv_2308_16402.exists_gdd_oa`.
  - `Papers.arxiv_2308_16402.complBlocks`, `Papers.arxiv_2308_16402.complDesignMatrix`,
    `Papers.arxiv_2308_16402.isGroupDivisibleDesign_compl`,
    `Papers.arxiv_2308_16402.isGroupDivisibleDesign_compl_of_two_le`,
    `Papers.arxiv_2308_16402.compl_lam2_eq_lam1_add_one`,
    `Papers.arxiv_2308_16402.compl_eOptimal_cMatrix`.
  - `Papers.arxiv_2308_16402.ag_hyperplanes_isGDD`,
    `Papers.arxiv_2308_16402.exists_gdd_agHyperplane`,
    `Papers.arxiv_2308_16402.exists_gdd_agHyperplane_eOptimal`,
    `Papers.arxiv_2308_16402.agTwoThreeHyperplaneMatrix`,
    `Papers.arxiv_2308_16402.contrastMinEigenvalue_cMatrix_agTwoThreeHyperplane`,
    `Papers.arxiv_2308_16402.agTwoThreeHyperplane_eOptimal`.

## Source correspondence

- `GDD-SBBD.tex` (`arXiv:2308.16402`, Section 6, lines 909–1003):
  - Lines 914–949 (Model, Definition of E-optimality, Takeuchi Theorems):
    `gdd_contrastMinEigenvalue_cMatrix`, `takeuchi_gdd_eOptimal_cMatrix`,
    `isGroupDivisibleDesign_of_isGDDTypeSBBDStar`, `isGDDTypeSBBDStar_eOptimal_cMatrix`,
    `contrastMinEigenvalue_cMatrix_ex2DesignMatrix`, `ex2DesignMatrix_eOptimal_cMatrix`.
  - Lines 951–956 (BIBD $(0, 1, k)$-partition property): `isGDD_of_bibdPartition`.
  - Lines 959–963 (`PG(n, q)` point–line BIBD and $t$-spread GDD Example):
    `pg_lines_isBIBD`, `pg_isSpread_iff_dvd`, `exists_gdd_pgSpread`.
  - Lines 965–968 (`AG(n, q)` parallel $t$-flat GDD Example):
    `ag_lines_isBIBD`, `exists_gdd_agParallel`.
  - Lines 970–972 (Orthogonal array GDD Example): `exists_gdd_oa`.
  - Lines 974–981 (Complement design Definition and Property):
    `complBlocks`, `complDesignMatrix`, `isGroupDivisibleDesign_compl`,
    `isGroupDivisibleDesign_compl_of_two_le`, `compl_lam2_eq_lam1_add_one`,
    `compl_eOptimal_cMatrix`.
  - Lines 983–1002 (`AG(n, q)` hyperplane parallel-class Property and Proof):
    `ag_hyperplanes_isGDD`, `exists_gdd_agHyperplane`, `exists_gdd_agHyperplane_eOptimal`,
    `agTwoThreeHyperplaneMatrix`, `contrastMinEigenvalue_cMatrix_agTwoThreeHyperplane`,
    `agTwoThreeHyperplane_eOptimal`.

## Formalization Notes

- **Section 6, lines 931–949 (Definition of E-optimality and Takeuchi Theorems)**:
  1. Line 936 evaluates E-optimality using eigenvalues of the raw matrix $X^\top X$ instead of
     the reduced treatment-information matrix $C(X, k) = \mathrm{diag}(X^\top \mathbf{1}) -
     k^{-1} X^\top X$ on the contrast subspace $\{\tau : \sum_v \tau_v = 0\}$. On
     `ex2DesignMatrix` ($\mathrm{GD}_{3, 4}(6, 3; 9)$ with $\lambda_2 = \lambda_1 + 1$),
     `contrastMinEigenvalue (ex2DesignMatrixᵀ * ex2DesignMatrix) = 0`, whereas the equal-size,
     equal-weight circulant $6$-design `ex6CircMatrix` has
     `contrastMinEigenvalue (ex6CircMatrixᵀ * ex6CircMatrix) ≥ 9 / 61 > 0`
     (`ex6CircMatrix_transpose_mul_gt_ex2DesignMatrix`).
  2. Taking literally the smallest *strictly positive* eigenvalue of $X^\top X$ (line 936) also
     violates Takeuchi's theorem: for `kTwoTwoIncidenceᵀ` ($\mathrm{GD}_{0, 1}(2, 2; 4)$ of
     block size $k = 2$, $8$ ones), $X^\top X$ has positive eigenvalue $2$
     (`exists_eigenvalue_two_kTwoTwoIncidence`), whereas the disconnected $4 \times 4$
     equiblock-sized design `disjointPairsFour` ($k = 2$, $8$ ones) has every positive eigenvalue
     of $X^\top X$ equal to $4 > 2$ (`disjointPairsFour_hermitian_pos_eigenvalue_eq_four`).
  3. Line 941 defines $\Omega$ only by the total number of ones $k N$ without requiring constant
     block size $k$, and line 948 omits constant block size $k \ge 2$ from the $\mathrm{SBBD}^*$
     statement. Under `cMatrix _ 2` and `genCMatrix`, the unequal-block $4 \times 4$ design
     `unequalBlocksFour` ($8$ ones) beats `kTwoTwoIncidenceᵀ` ($2 > 1$,
     `unequalBlocksFour_beats_kTwoTwoIncidence`), and the non-constant-block-size
     $\mathrm{SBBD}^*(2, 2, 6; (3, 1, 2, 2))$ `ex6UnequalSBBD` ($\lambda_2 = \lambda_1 + 1$,
     $12$ ones) loses to `unequalBlocksSix` ($2 < 3$, `unequalBlocksSix_beats_ex6UnequalSBBD`).
  With `cMatrix` and constant block size $k \ge 2$ on both the design and competitors in $\Omega$,
  Takeuchi's E-optimality holds (`takeuchi_gdd_eOptimal_cMatrix`,
  `isGDDTypeSBBDStar_eOptimal_cMatrix`).
-/

@[expose] public section

open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2308_16402

/-! ### Section 1: Contrast Spectrum, E-Optimality, and Repaired Takeuchi Theorems -/

section TakeuchiOptimality

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]
variable {g : X → ι} {B : Matrix X b ℝ} {r k lam1 lam2 m n : ℕ}

/-- Minimum contrast eigenvalue of the reduced information matrix $C(B^\top, k)$ of a group
divisible design with $m \ge 1$, $k \ge 1$, and $\lambda_1 \le \lambda_2$:
$\lambda_{\min}^{\mathrm{contrast}}(C(B^\top, k)) = \bigl(r(k - 1) + \lambda_1\bigr) / k$. -/
theorem gdd_contrastMinEigenvalue_cMatrix [DecidableEq X]
    (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m n)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hlam : lam1 ≤ lam2) :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix Bᵀ k) (BlockDesign.isSymm_cMatrix Bᵀ k) =
      ((r : ℝ) * ((k : ℝ) - 1) + lam1) / k :=
  h.contrastMinEigenvalue_cMatrix hm hk hlam

/-- **Takeuchi's E-optimality theorem**: among all equiblock-sized $\{0, 1\}$-designs
`X' : Matrix b' X ℝ` of block size `k ≥ 2` and total weight `|b'| * k = |b| * k`, any group
divisible design with `m ≥ 1` and `λ₂ = λ₁ + 1` maximizes
$\lambda_{\min}^{\mathrm{contrast}}(C(X', k))$. -/
theorem takeuchi_gdd_eOptimal_cMatrix [DecidableEq X]
    (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m n)
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hlam : lam2 = lam1 + 1)
    {b' : Type*} [Fintype b'] (X' : Matrix b' X ℝ)
    (hzo : AssociationScheme.IsZeroOneMatrix X')
    (hblock : ∀ j : b', ∑ x : X, X' j x = k)
    (hcard : Fintype.card b' * k = Fintype.card b * k) :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' k) (BlockDesign.isSymm_cMatrix X' k) ≤
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix Bᵀ k)
        (BlockDesign.isSymm_cMatrix Bᵀ k) :=
  h.eOptimal_cMatrix hm hk hlam X' hzo hblock hcard

/-- Every equiblock-sized GDD-type $\mathrm{SBBD}^*$ on `V₁ × V₂` with `2 ≤ Fintype.card V₂`
forms a group divisible design with `m = Fintype.card V₁` groups of size `n = Fintype.card V₂`. -/
theorem isGroupDivisibleDesign_of_isGDDTypeSBBDStar {B V₁ V₂ : Type*} [Fintype B] [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] {X : Matrix B (V₁ × V₂) ℝ} {r k lam1 lam2 : ℕ}
    (h : IsGDDTypeSBBDStar X r lam1 lam2 lam2) (hV2 : 2 ≤ Fintype.card V₂)
    (hblock : ∀ b : B, ∑ e : V₁ × V₂, X b e = k) :
    BlockDesign.IsGroupDivisibleDesign (Prod.fst : V₁ × V₂ → V₁) Xᵀ
      r k lam1 lam2 (Fintype.card V₁) (Fintype.card V₂) := by
  classical
  refine
    { isZeroOne := fun e b ↦ h.1.1 b e
      card_groups := rfl
      two_le_n := hV2
      card_fiber := fun i ↦ ?_
      row_sum := fun ⟨i, j⟩ ↦ ?_
      col_sum := fun b ↦ by simpa [Matrix.transpose_apply] using hblock b
      same_group_pair := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne hfst ↦ ?_
      diff_group_pair := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hfst ↦ ?_ }
  · rw [← Finset.card_univ (α := V₂)]
    refine Finset.card_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro e₁ he₁ e₂ he₂ h2
      rw [Finset.mem_filter] at he₁ he₂
      exact Prod.ext (he₁.2.trans he₂.2.symm) h2
    · intro j _; exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · have hmul : ((submatrixX X i)ᵀ * submatrixX X i) j j = ∑ b : B, Xᵀ (i, j) b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, submatrixX_apply]
      exact Finset.sum_congr rfl fun b _ ↦ h.1.1.mul_self_entry b (i, j)
    rw [← hmul]
    exact h.1.2.1 i j
  · dsimp at hfst
    subst hfst
    have hj : j₁ ≠ j₂ := fun heq ↦ hne (Prod.ext rfl heq)
    have hmul : (Xᵀ * Xᵀᵀ) (i₁, j₁) (i₁, j₂) = ((submatrixX X i₁)ᵀ * submatrixX X i₁) j₁ j₂ := by
      simp [Matrix.mul_apply]
    rw [hmul]
    exact h.1.2.2.1 i₁ j₁ j₂ hj
  · dsimp at hfst
    have hmul : (Xᵀ * Xᵀᵀ) (i₁, j₁) (i₂, j₂) = ((submatrixX X i₁)ᵀ * submatrixX X i₂) j₁ j₂ := by
      simp [Matrix.mul_apply]
    rw [hmul]
    by_cases hj : j₁ = j₂
    · subst hj; exact h.1.2.2.2.1 i₁ i₂ hfst j₁
    · exact h.1.2.2.2.2 i₁ i₂ hfst j₁ j₂ hj

/-- Exact minimum contrast eigenvalue of the reduced information matrix $C(X, k)$ for an
equiblock-sized GDD-type $\mathrm{SBBD}^*$ on `V₁ × V₂`. -/
theorem isGDDTypeSBBDStar_contrastMinEigenvalue_cMatrix {B V₁ V₂ : Type*} [Fintype B] [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] {X : Matrix B (V₁ × V₂) ℝ} {r k lam1 lam2 : ℕ}
    (h : IsGDDTypeSBBDStar X r lam1 lam2 lam2) (hV1 : 1 ≤ Fintype.card V₁)
    (hV2 : 2 ≤ Fintype.card V₂) (hk : 1 ≤ k) (hlam : lam1 ≤ lam2)
    (hblock : ∀ b : B, ∑ e : V₁ × V₂, X b e = k) :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X k) (BlockDesign.isSymm_cMatrix X k) =
      ((r : ℝ) * ((k : ℝ) - 1) + lam1) / k := by
  have hgdd := isGroupDivisibleDesign_of_isGDDTypeSBBDStar h hV2 hblock
  simpa [Matrix.transpose_transpose] using hgdd.contrastMinEigenvalue_cMatrix hV1 hk hlam

/-- **Repaired Takeuchi E-optimality theorem for GDD-type $\mathrm{SBBD}^*$**: an equiblock-sized
GDD-type $\mathrm{SBBD}^*$ on `V₁ × V₂` with `1 ≤ Fintype.card V₁`, `2 ≤ Fintype.card V₂`,
block size `k ≥ 2`, and `λ₂ = λ₁ + 1` maximizes $\lambda_{\min}^{\mathrm{contrast}}(C(X', k))$
among all equiblock-sized $\{0, 1\}$-designs `X'` of block size `k` and total weight
`|b'| * k = |B| * k`. -/
theorem isGDDTypeSBBDStar_eOptimal_cMatrix {B V₁ V₂ : Type*} [Fintype B] [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] {X : Matrix B (V₁ × V₂) ℝ} {r k lam1 lam2 : ℕ}
    (h : IsGDDTypeSBBDStar X r lam1 lam2 lam2) (hV1 : 1 ≤ Fintype.card V₁)
    (hV2 : 2 ≤ Fintype.card V₂) (hblock : ∀ b : B, ∑ e : V₁ × V₂, X b e = k)
    (hk : 2 ≤ k) (hlam : lam2 = lam1 + 1)
    {b' : Type*} [Fintype b'] (X' : Matrix b' (V₁ × V₂) ℝ)
    (hzo : AssociationScheme.IsZeroOneMatrix X')
    (hblock' : ∀ j : b', ∑ e : V₁ × V₂, X' j e = k)
    (hcard : Fintype.card b' * k = Fintype.card B * k) :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' k) (BlockDesign.isSymm_cMatrix X' k) ≤
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X k)
        (BlockDesign.isSymm_cMatrix X k) := by
  have hgdd := isGroupDivisibleDesign_of_isGDDTypeSBBDStar h hV2 hblock
  simpa [Matrix.transpose_transpose] using hgdd.eOptimal_cMatrix hV1 hk hlam X' hzo hblock' hcard

/-- Every block (row) of `ex2DesignMatrix` has constant size `6`. -/
lemma row_sum_ex2DesignMatrix (b : Fin 9) :
    ∑ e : Fin 3 × Fin 3, ex2DesignMatrix b e = (6 : ℕ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  fin_cases b <;> norm_num [ex2DesignMatrix_apply, ex2Bit_def, row33_def]

/-- The minimum contrast eigenvalue of $C(\mathrm{ex2DesignMatrix}, 6)$ is $11 / 2$. -/
theorem contrastMinEigenvalue_cMatrix_ex2DesignMatrix :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix ex2DesignMatrix 6)
      (BlockDesign.isSymm_cMatrix ex2DesignMatrix 6) = 11 / 2 := by
  have hstar : IsGDDTypeSBBDStar ex2DesignMatrix 6 3 4 4 :=
    ⟨isGDDTypeSBBD_ex2DesignMatrix.1.1, rfl⟩
  rw [isGDDTypeSBBDStar_contrastMinEigenvalue_cMatrix hstar (by decide) (by decide) (by decide)
    (by decide) row_sum_ex2DesignMatrix]
  norm_num

/-- `ex2DesignMatrix` is E-optimal in $\Omega_{9, 9, 6}$ among all $9$-block, $9$-point,
equiblock-sized $\{0, 1\}$-designs of block size $6$. -/
theorem ex2DesignMatrix_eOptimal_cMatrix {b' : Type*} [Fintype b']
    (X' : Matrix b' (Fin 3 × Fin 3) ℝ) (hzo : AssociationScheme.IsZeroOneMatrix X')
    (hblock' : ∀ j : b', ∑ e : Fin 3 × Fin 3, X' j e = (6 : ℕ))
    (hcard : Fintype.card b' = 9) :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' 6) (BlockDesign.isSymm_cMatrix X' 6) ≤
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix ex2DesignMatrix 6)
        (BlockDesign.isSymm_cMatrix ex2DesignMatrix 6) := by
  have hstar : IsGDDTypeSBBDStar ex2DesignMatrix 6 3 4 4 :=
    ⟨isGDDTypeSBBD_ex2DesignMatrix.1.1, rfl⟩
  exact isGDDTypeSBBDStar_eOptimal_cMatrix hstar (by decide) (by decide) row_sum_ex2DesignMatrix
    (by decide) rfl X' hzo hblock' (by rw [hcard, Fintype.card_fin])

end TakeuchiOptimality

/-! ### Section 2: Erratum 3 Disproofs -/

section Erratum3

/-- For any real matrix `X`, `Xᵀ * X` is symmetric. -/
lemma isSymm_transpose_mul {B V : Type*} [Fintype B] (X : Matrix B V ℝ) :
    (Xᵀ * X).IsSymm := by
  ext u v; simp [Matrix.mul_apply, mul_comm]

private lemma dotProduct_transpose_mul_nonneg {B V : Type*} [Fintype B] [Fintype V]
    (X : Matrix B V ℝ) (w : V → ℝ) :
    0 ≤ w ⬝ᵥ ((Xᵀ * X) *ᵥ w) := by
  have hrew : w ⬝ᵥ ((Xᵀ * X) *ᵥ w) = (X *ᵥ w) ⬝ᵥ (X *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hrew, dotProduct]
  exact Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _

/-! #### Part (a): Failure of E-optimality via `Xᵀ X` contrast eigenvalues -/

/-- The raw information matrix $X^\top X$ of `ex2DesignMatrix` has minimum contrast eigenvalue
equal to $0$. -/
theorem contrastMinEigenvalue_ex2DesignMatrix_transpose_mul :
    BlockDesign.contrastMinEigenvalue (ex2DesignMatrixᵀ * ex2DesignMatrix)
      (isSymm_transpose_mul ex2DesignMatrix) = 0 := by
  have hge : 0 ≤ BlockDesign.contrastMinEigenvalue (ex2DesignMatrixᵀ * ex2DesignMatrix)
      (isSymm_transpose_mul ex2DesignMatrix) :=
    BlockDesign.contrastMinEigenvalue_nonneg_of_posSemidef _ _ fun w _ ↦
      dotProduct_transpose_mul_nonneg ex2DesignMatrix w
  let w : Fin 3 × Fin 3 → ℝ := fun e ↦ if e.1 = 0 then 1 else if e.1 = 1 then -1 else 0
  have hw0 : w ≠ 0 := fun h ↦ by
    have hval := congr_fun h (0, 0)
    simp [w] at hval
  have hsum : ∑ e : Fin 3 × Fin 3, w e = 0 := by
    rw [Fintype.sum_prod_type]
    simp [w, Fin.sum_univ_three]
    norm_num
  have hker : (ex2DesignMatrixᵀ * ex2DesignMatrix) *ᵥ w = 0 := by
    rw [ex2DesignMatrix_transpose_mul]
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.sub_apply, AssociationScheme.allOnes_apply, smul_eq_mul, Pi.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [w] <;> norm_num
  have hle : BlockDesign.contrastMinEigenvalue (ex2DesignMatrixᵀ * ex2DesignMatrix)
      (isSymm_transpose_mul ex2DesignMatrix) ≤ 0 :=
    BlockDesign.contrastMinEigenvalue_nonpos_of_exists_contrast_ker _ _ ⟨w, hw0, hsum, hker⟩
  exact le_antisymm hle hge

/-- Equivalence identifying `Fin 3 × Fin 3` with `ZMod 9` via $(i, j) \mapsto 3 i + j \pmod 9$. -/
def prodThreeEquivZModNine : Fin 3 × Fin 3 ≃ ZMod 9 where
  toFun e := ((3 * e.1.1 + e.2.1 : ℕ) : ZMod 9)
  invFun x := (⟨x.val / 3, by have := x.val_lt; omega⟩, ⟨x.val % 3, by omega⟩)
  left_inv e := by
    rcases e with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  right_inv x := by
    have hlt : 3 * (x.val / 3) + x.val % 3 = x.val := Nat.div_add_mod x.val 3
    apply Fin.ext
    change (3 * (x.val / 3) + x.val % 3) % 9 = x.val
    rw [hlt, Nat.mod_eq_of_lt x.val_lt]

/-- Forward evaluation of `prodThreeEquivZModNine`. -/
@[simp, grind =]
lemma prodThreeEquivZModNine_apply (e : Fin 3 × Fin 3) :
    prodThreeEquivZModNine e = ((3 * e.1.1 + e.2.1 : ℕ) : ZMod 9) := rfl

/-- The $9 \times 9$ circulant $6$-design on `ZMod 9 × (Fin 3 × Fin 3)` obtained as the
complement of $\{b, b + 1, b + 3\}$ for each $b \in \mathbb{Z}/9\mathbb{Z}$. -/
def ex6CircMatrix : Matrix (ZMod 9) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun b e ↦
    let x := prodThreeEquivZModNine e
    if x = b ∨ x = b + 1 ∨ x = b + 3 then 0 else 1

/-- Definitional unfolding of `ex6CircMatrix`. -/
lemma ex6CircMatrix_def :
    ex6CircMatrix = Matrix.of fun b e ↦
      let x := prodThreeEquivZModNine e
      if x = b ∨ x = b + 1 ∨ x = b + 3 then 0 else 1 := rfl

/-- Entrywise evaluation of `ex6CircMatrix`. -/
@[simp, grind =]
lemma ex6CircMatrix_apply (b : ZMod 9) (e : Fin 3 × Fin 3) :
    ex6CircMatrix b e =
      if prodThreeEquivZModNine e = b ∨ prodThreeEquivZModNine e = b + 1 ∨
          prodThreeEquivZModNine e = b + 3
      then 0 else 1 := rfl

/-- `ex6CircMatrix` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_ex6CircMatrix : AssociationScheme.IsZeroOneMatrix ex6CircMatrix :=
  fun b e ↦ by
    dsimp [ex6CircMatrix]
    split_ifs <;> simp

/-- Every block (row) of `ex6CircMatrix` has constant size `6`. -/
lemma row_sum_ex6CircMatrix (b : ZMod 9) :
    ∑ e : Fin 3 × Fin 3, ex6CircMatrix b e = (6 : ℕ) := by
  have hsum : ∑ e : Fin 3 × Fin 3, ex6CircMatrix b e =
      ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1) :=
    Equiv.sum_comp prodThreeEquivZModNine
      (fun x : ZMod 9 ↦ if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1)
  rw [hsum]
  have hshift : ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1) =
      ∑ y : ZMod 9, (if y = 0 ∨ y = 1 ∨ y = 3 then (0 : ℝ) else 1) := by
    refine (Equiv.sum_comp (Equiv.addLeft b)
      (fun x : ZMod 9 ↦ if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1)).symm.trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp
  rw [hshift]
  have hnat : (∑ y : ZMod 9, (if y = 0 ∨ y = 1 ∨ y = 3 then (0 : ℕ) else 1)) = 6 := by decide
  have hreal : ∑ y : ZMod 9, (if y = 0 ∨ y = 1 ∨ y = 3 then (0 : ℝ) else 1) = 6 := by
    exact_mod_cast hnat
  exact hreal.trans (by norm_num)

private def circInvCoeffInt : ZMod 9 → ℤ
  | 0 => 13 | 1 => -2 | 2 => -8 | 3 => -5 | 4 => 7 | 5 => 1 | 6 => 4 | 7 => -11 | 8 => 10

private def circInvCoeff (j : ZMod 9) : ℝ := (circInvCoeffInt j : ℝ)

private lemma circInvCoeff_conv (j : ZMod 9) :
    circInvCoeff j + circInvCoeff (j - 1) + circInvCoeff (j - 3) =
      if j = 0 then (27 : ℝ) else 0 := by
  have hint : circInvCoeffInt j + circInvCoeffInt (j - 1) + circInvCoeffInt (j - 3) =
      if j = 0 then (27 : ℤ) else 0 := by
    revert j
    decide
  have hcast := congrArg (Int.cast (R := ℝ)) hint
  simpa [circInvCoeff] using hcast

private lemma circInvCoeff_sum_sq : ∑ j : ZMod 9, circInvCoeff j ^ 2 = (549 : ℝ) := by
  have hint : ∑ j : ZMod 9, circInvCoeffInt j ^ 2 = (549 : ℤ) := by decide
  simp only [circInvCoeff]
  exact_mod_cast hint

/-- Contrast-subspace coercivity bound for `ex6CircMatrixᵀ * ex6CircMatrix`:
for every mean-zero vector $w$, $(9 / 61)(w \cdot w) \le w \cdot (X^\top X w)$. -/
theorem dotProduct_ex6CircMatrix_transpose_mul_ge {w : Fin 3 × Fin 3 → ℝ}
    (hw : ∑ e : Fin 3 × Fin 3, w e = 0) :
    (9 / 61 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((ex6CircMatrixᵀ * ex6CircMatrix) *ᵥ w) := by
  let v : ZMod 9 → ℝ := fun x ↦ w (prodThreeEquivZModNine.symm x)
  have hv_sum : ∑ x : ZMod 9, v x = 0 := by
    simpa [v] using (Equiv.sum_comp prodThreeEquivZModNine.symm w).trans hw
  have hv_sq : v ⬝ᵥ v = w ⬝ᵥ w := by
    simpa [v, dotProduct] using
      Equiv.sum_comp prodThreeEquivZModNine.symm (fun e ↦ w e * w e)
  let u : ZMod 9 → ℝ := fun b ↦ v b + v (b + 1) + v (b + 3)
  have hmulVec : ∀ b : ZMod 9, (ex6CircMatrix *ᵥ w) b = -u b := fun b ↦ by
    have hcomp : ∑ e : Fin 3 × Fin 3, ex6CircMatrix b e * w e =
        ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1) * v x := by
      rw [← Equiv.sum_comp prodThreeEquivZModNine]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [v, prodThreeEquivZModNine.symm_apply_apply, ex6CircMatrix_apply]
    change ∑ e : Fin 3 × Fin 3, ex6CircMatrix b e * w e = -(v b + v (b + 1) + v (b + 3))
    rw [hcomp]
    have hsplit : ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1) * v x =
        (∑ x : ZMod 9, v x) -
          ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (1 : ℝ) else 0) * v x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    have h3 : ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (1 : ℝ) else 0) * v x =
        v b + v (b + 1) + v (b + 3) := by
      have hne1 : b ≠ b + 1 := fun h ↦ by
        have h1 : (1 : ZMod 9) = 0 := by simpa using h.symm
        exact absurd h1 (by decide)
      have hne2 : b ≠ b + 3 := fun h ↦ by
        have h3' : (3 : ZMod 9) = 0 := by simpa using h.symm
        exact absurd h3' (by decide)
      have hne3 : b + 1 ≠ b + 3 := fun h ↦ by
        rw [add_left_cancel_iff] at h
        exact absurd h (by decide)
      have hfin : ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (1 : ℝ) else 0) * v x =
          ∑ x : ZMod 9, ((if x = b then v b else 0) + (if x = b + 1 then v (b + 1) else 0) +
            (if x = b + 3 then v (b + 3) else 0)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h0 : x = b
        · subst h0; simp [hne1, hne2]
        · by_cases h1 : x = b + 1
          · subst h1; simp [Ne.symm hne1, hne3]
          · by_cases h2 : x = b + 3
            · subst h2; simp [Ne.symm hne2, Ne.symm hne3]
            · simp [h0, h1, h2]
      rw [hfin, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [hsplit, hv_sum, zero_sub, h3]
  have hquad : w ⬝ᵥ ((ex6CircMatrixᵀ * ex6CircMatrix) *ᵥ w) = u ⬝ᵥ u := by
    have hrew : w ⬝ᵥ ((ex6CircMatrixᵀ * ex6CircMatrix) *ᵥ w) =
        (ex6CircMatrix *ᵥ w) ⬝ᵥ (ex6CircMatrix *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hrew]
    simp only [dotProduct, hmulVec, neg_mul_neg]
  have hinv : ∀ i : ZMod 9, ∑ j : ZMod 9, circInvCoeff j * u (i + j) = 27 * v i := fun i ↦ by
    simp only [u, mul_add, Finset.sum_add_distrib]
    have hshift1 : ∑ j : ZMod 9, circInvCoeff j * v (i + j + 1) =
        ∑ j : ZMod 9, circInvCoeff (j - 1) * v (i + j) := by
      refine (Equiv.sum_comp (Equiv.subRight (1 : ZMod 9))
        (fun j ↦ circInvCoeff j * v (i + j + 1))).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sub_eq_add_neg, add_assoc]
    have hshift3 : ∑ j : ZMod 9, circInvCoeff j * v (i + j + 3) =
        ∑ j : ZMod 9, circInvCoeff (j - 3) * v (i + j) := by
      refine (Equiv.sum_comp (Equiv.subRight (3 : ZMod 9))
        (fun j ↦ circInvCoeff j * v (i + j + 3))).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sub_eq_add_neg, add_assoc]
    rw [hshift1, hshift3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcomb : ∑ j : ZMod 9, (circInvCoeff j * v (i + j) + circInvCoeff (j - 1) * v (i + j) +
          circInvCoeff (j - 3) * v (i + j)) =
        ∑ j : ZMod 9, (if j = 0 then (27 : ℝ) else 0) * v (i + j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, ← add_mul, circInvCoeff_conv j]
    rw [hcomb]
    simp
  have hpoint : ∀ i : ZMod 9, (27 * v i) ^ 2 ≤ 549 * (u ⬝ᵥ u) := fun i ↦ by
    rw [← hinv i]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ circInvCoeff (fun j ↦ u (i + j))
    have hu_shift : ∑ j : ZMod 9, u (i + j) ^ 2 = u ⬝ᵥ u := by
      rw [dotProduct]
      simp_rw [sq]
      exact Equiv.sum_comp (Equiv.addLeft i) (fun x ↦ u x * u x)
    rw [circInvCoeff_sum_sq, hu_shift] at hcs
    exact hcs
  have hsum_ineq : 729 * (v ⬝ᵥ v) ≤ 9 * 549 * (u ⬝ᵥ u) := by
    have hsum_cs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod 9))) ↦ hpoint i
    have hlhs : ∑ i : ZMod 9, (27 * v i) ^ 2 = 729 * (v ⬝ᵥ v) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrhs : ∑ _i : ZMod 9, 549 * (u ⬝ᵥ u) = 9 * 549 * (u ⬝ᵥ u) := by
      simp [Finset.card_univ, ZMod.card]
      ring
    linarith
  rw [hquad, ← hv_sq]
  linarith

/-- The minimum contrast eigenvalue of `ex6CircMatrixᵀ * ex6CircMatrix` is at least $9 / 61 > 0$.
-/
theorem contrastMinEigenvalue_ex6CircMatrix_transpose_mul_ge :
    (9 / 61 : ℝ) ≤ BlockDesign.contrastMinEigenvalue (ex6CircMatrixᵀ * ex6CircMatrix)
      (isSymm_transpose_mul ex6CircMatrix) :=
  BlockDesign.le_contrastMinEigenvalue_of_forall_dotProduct _ _ (by decide) fun _ _ hw ↦
    dotProduct_ex6CircMatrix_transpose_mul_ge hw

/-- Erratum 3(a) disproof: in $\Omega_{9, 9, 6}$, `ex6CircMatrixᵀ * ex6CircMatrix` has strictly
larger minimum contrast eigenvalue than `ex2DesignMatrixᵀ * ex2DesignMatrix` ($0 < 9/61 \le
\lambda_{\min}^{\mathrm{contrast}}$), even though `ex2DesignMatrix` is a $\mathrm{GD}_{3,4}(6,3;9)$
with $\lambda_2 = \lambda_1 + 1$. -/
theorem ex6CircMatrix_transpose_mul_gt_ex2DesignMatrix :
    BlockDesign.contrastMinEigenvalue (ex2DesignMatrixᵀ * ex2DesignMatrix)
        (isSymm_transpose_mul ex2DesignMatrix) <
      BlockDesign.contrastMinEigenvalue (ex6CircMatrixᵀ * ex6CircMatrix)
        (isSymm_transpose_mul ex6CircMatrix) := by
  have h0 := contrastMinEigenvalue_ex2DesignMatrix_transpose_mul
  have hge := contrastMinEigenvalue_ex6CircMatrix_transpose_mul_ge
  linarith

private def circWitnessInt : ZMod 9 → ℤ
  | 0 | 1 | 2 | 3 => 1
  | 4 => 0
  | 5 | 6 | 7 | 8 => -1

/-- On the genuine reduced information matrix `cMatrix _ 6`, `ex2DesignMatrix` strictly outperforms
`ex6CircMatrix` ($\lambda_{\min}^{\mathrm{contrast}}(C(\mathrm{ex6CircMatrix}, 6)) \le 43/8 <
11/2$). -/
theorem contrastMinEigenvalue_cMatrix_ex6CircMatrix_lt :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix ex6CircMatrix 6)
        (BlockDesign.isSymm_cMatrix ex6CircMatrix 6) <
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix ex2DesignMatrix 6)
        (BlockDesign.isSymm_cMatrix ex2DesignMatrix 6) := by
  let v : ZMod 9 → ℝ := fun x ↦ (circWitnessInt x : ℝ)
  let w : Fin 3 × Fin 3 → ℝ := fun e ↦ v (prodThreeEquivZModNine e)
  have hw0 : w ≠ 0 := fun h ↦ by
    have hval := congr_fun h (0, 0)
    simp [w, v, circWitnessInt] at hval
  have hw_sum : ∑ e : Fin 3 × Fin 3, w e = 0 := by
    have hv0 : ∑ x : ZMod 9, circWitnessInt x = 0 := by decide
    have hv_real : ∑ x : ZMod 9, v x = 0 := by
      simp only [v]
      exact_mod_cast hv0
    exact (Equiv.sum_comp prodThreeEquivZModNine v).trans hv_real
  have hw_dot : w ⬝ᵥ w = 8 := by
    have hv8 : ∑ x : ZMod 9, circWitnessInt x * circWitnessInt x = 8 := by decide
    have hv_real : ∑ x : ZMod 9, v x * v x = 8 := by
      simp only [v]
      exact_mod_cast hv8
    rw [dotProduct]
    exact (Equiv.sum_comp prodThreeEquivZModNine (fun x ↦ v x * v x)).trans hv_real
  have hcol : ∀ e : Fin 3 × Fin 3, ∑ b : ZMod 9, ex6CircMatrix b e = 6 := fun e ↦ by
    let x := prodThreeEquivZModNine e
    have hshift : ∑ b : ZMod 9, ex6CircMatrix b e =
        ∑ y : ZMod 9, (if y = 0 ∨ y = 1 ∨ y = 3 then (0 : ℝ) else 1) := by
      refine (Equiv.sum_comp (Equiv.subLeft x) (fun b ↦ ex6CircMatrix b e)).symm.trans ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h0 : x = x - y ↔ y = 0 := by constructor <;> intro h <;> linear_combination h
      have h1 : x = x - y + 1 ↔ y = 1 := by constructor <;> intro h <;> linear_combination h
      have h3 : x = x - y + 3 ↔ y = 3 := by constructor <;> intro h <;> linear_combination h
      simp only [ex6CircMatrix_apply, Equiv.subLeft_apply, x, h0, h1, h3]
    rw [hshift]
    have hnat : (∑ y : ZMod 9, (if y = 0 ∨ y = 1 ∨ y = 3 then (0 : ℕ) else 1)) = 6 := by decide
    exact_mod_cast hnat
  have hXw_sq : (ex6CircMatrix *ᵥ w) ⬝ᵥ (ex6CircMatrix *ᵥ w) = 30 := by
    have hXw : ∀ b : ZMod 9,
        (ex6CircMatrix *ᵥ w) b = (-(circWitnessInt b + circWitnessInt (b + 1) +
          circWitnessInt (b + 3)) : ℤ) := fun b ↦ by
      have hcomp : ∑ e : Fin 3 × Fin 3, ex6CircMatrix b e * w e =
          ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1) * v x := by
        refine (Equiv.sum_comp prodThreeEquivZModNine
          (fun x ↦ (if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1) * v x)).symm.trans ?_
        rfl
      have hint : ∀ b' : ZMod 9,
          (∑ x : ZMod 9, (if x = b' ∨ x = b' + 1 ∨ x = b' + 3 then (0 : ℤ) else 1) *
            circWitnessInt x) =
          -(circWitnessInt b' + circWitnessInt (b' + 1) + circWitnessInt (b' + 3)) := by
        decide
      have hreal : ∑ x : ZMod 9, (if x = b ∨ x = b + 1 ∨ x = b + 3 then (0 : ℝ) else 1) * v x =
          ((-(circWitnessInt b + circWitnessInt (b + 1) + circWitnessInt (b + 3)) : ℤ) : ℝ) := by
        have hcast := congrArg (Int.cast (R := ℝ)) (hint b)
        push_cast at hcast
        simpa [v] using hcast
      change ∑ e : Fin 3 × Fin 3, ex6CircMatrix b e * w e = _
      rw [hcomp, hreal]
    have hint_sq : ∑ b : ZMod 9,
        (-(circWitnessInt b + circWitnessInt (b + 1) + circWitnessInt (b + 3))) *
          (-(circWitnessInt b + circWitnessInt (b + 1) + circWitnessInt (b + 3))) = (30 : ℤ) := by
      decide
    rw [dotProduct]
    simp only [hXw]
    exact_mod_cast hint_sq
  have hquad : w ⬝ᵥ (BlockDesign.cMatrix ex6CircMatrix 6 *ᵥ w) = 43 := by
    rw [BlockDesign.cMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hdiag : w ⬝ᵥ (Matrix.diagonal (fun e ↦ ∑ b : ZMod 9, ex6CircMatrix b e) *ᵥ w) = 48 := by
      simp_rw [hcol, dotProduct, Matrix.mulVec_diagonal]
      have : ∑ e : Fin 3 × Fin 3, w e * (6 * w e) = 6 * (w ⬝ᵥ w) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      rw [this, hw_dot]
      norm_num
    have hxt : w ⬝ᵥ ((ex6CircMatrixᵀ * ex6CircMatrix) *ᵥ w) = 30 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hXw_sq]
    rw [hdiag, hxt]
    norm_num
  have hle := BlockDesign.contrastMinEigenvalue_le_rayleigh_fun
    (BlockDesign.cMatrix ex6CircMatrix 6) (BlockDesign.isSymm_cMatrix ex6CircMatrix 6) hw0 hw_sum
  rw [hquad, hw_dot] at hle
  rw [contrastMinEigenvalue_cMatrix_ex2DesignMatrix]
  linarith

/-! #### Part (b): Failure of E-optimality via smallest positive eigenvalue of `Xᵀ X` -/

/-- The information matrix `kTwoTwoIncidence * kTwoTwoIncidenceᵀ` of the $\mathrm{GD}_{0,1}(2,2;4)$
design `kTwoTwoIncidenceᵀ` has `2` as a strictly positive eigenvalue. -/
theorem exists_eigenvalue_two_kTwoTwoIncidence :
    let X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := BlockDesign.kTwoTwoIncidenceᵀ
    let v : Fin 2 × Fin 2 → ℝ := fun e ↦ if e.1 = 0 ∧ e.2 = 0 then 1 else
      if e.1 = 0 ∧ e.2 = 1 then -1 else 0
    v ≠ 0 ∧ ∑ e : Fin 2 × Fin 2, v e = 0 ∧ (Xᵀ * X) *ᵥ v = (2 : ℝ) • v ∧
      ∃ i : Fin 2 × Fin 2,
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_transpose_mul X)).eigenvalues i = 2 := by
  intro X v
  have hv0 : v ≠ 0 := fun h ↦ by
    have hv := congr_fun h (0, 0)
    simp [v] at hv
  have hv_sum : ∑ e : Fin 2 × Fin 2, v e = 0 := by
    rw [Fintype.sum_prod_type]
    simp [v, Fin.sum_univ_two]
  have heig : (Xᵀ * X) *ᵥ v = (2 : ℝ) • v := by
    have hmul : Xᵀ * X = (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) -
        Matrix.groupBlockMatrix (Prod.fst : Fin 2 × Fin 2 → Fin 2) ℝ +
        AssociationScheme.allOnes (Fin 2 × Fin 2) ℝ := by
      have hmt := BlockDesign.isSemiregularGDD_kTwoTwoIncidence.1.mul_transpose_eq
      change BlockDesign.kTwoTwoIncidence * BlockDesign.kTwoTwoIncidenceᵀ = _ at hmt
      simpa [X, Matrix.transpose_transpose, sub_eq_add_neg, add_assoc] using hmt
    rw [hmul]
    ext ⟨i, j⟩
    simp only [Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [v]
  have hchar : (Xᵀ * X).charpoly =
      (Polynomial.X - Polynomial.C (4 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 1 *
        (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2 := by
    have hc := BlockDesign.isSemiregularGDD_kTwoTwoIncidence.1.charpoly_mul_transpose
      (by decide : 1 ≤ 2)
    have hc' : (Xᵀ * X).charpoly =
        (Polynomial.X - Polynomial.C ((2 : ℕ) * (2 : ℕ) : ℝ)) *
          (Polynomial.X - Polynomial.C (((2 : ℕ) * (2 : ℕ) : ℝ) - ((2 : ℕ) * (2 : ℕ) : ℝ) *
            (1 : ℕ))) ^ (2 - 1) *
          (Polynomial.X - Polynomial.C ((2 : ℝ) - (0 : ℕ))) ^ (2 * (2 - 1)) := by
      simpa [X, Matrix.transpose_transpose] using hc
    rw [hc']
    have h22 : ((2 : ℕ) * (2 : ℕ) : ℝ) = 4 := by norm_num
    rw [h22]
    norm_num
  have hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_transpose_mul X)
  have hroot : (2 : ℝ) ∈ (Xᵀ * X).charpoly.roots := by
    rw [hchar, Polynomial.roots_mul, Multiset.mem_add]
    · right
      rw [Polynomial.roots_pow]
      simp
    · exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)))
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  rw [hH.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hroot
  obtain ⟨i, _, hi⟩ := hroot
  exact ⟨hv0, hv_sum, heig, ⟨i, hi⟩⟩

/-- A disconnected $4 \times 4$ equiblock-sized $\{0, 1\}$-design on `Fin 2 × Fin 2` of block
size $k = 2$ (total weight $8$): blocks `0, 1` repeat `{(0, 0), (0, 1)}` and blocks `2, 3` repeat
`{(1, 0), (1, 1)}`. -/
def disjointPairsFour : Matrix (Fin 4) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun j e ↦
    if j.val < 2 then (if e.1 = 0 then 1 else 0) else (if e.1 = 1 then 1 else 0)

/-- Definitional unfolding of `disjointPairsFour`. -/
lemma disjointPairsFour_def :
    disjointPairsFour = Matrix.of fun j e ↦
      if j.val < 2 then (if e.1 = 0 then 1 else 0) else (if e.1 = 1 then 1 else 0) := rfl

/-- Entrywise evaluation of `disjointPairsFour`. -/
@[simp, grind =]
lemma disjointPairsFour_apply (j : Fin 4) (e : Fin 2 × Fin 2) :
    disjointPairsFour j e =
      if j.val < 2 then (if e.1 = 0 then 1 else 0) else (if e.1 = 1 then 1 else 0) := rfl

/-- `disjointPairsFour` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_disjointPairsFour : AssociationScheme.IsZeroOneMatrix disjointPairsFour :=
  fun j e ↦ by fin_cases j <;> fin_cases e <;> simp

/-- Every block (row) of `disjointPairsFour` has constant size `2`. -/
lemma row_sum_disjointPairsFour (j : Fin 4) :
    ∑ e : Fin 2 × Fin 2, disjointPairsFour j e = (2 : ℕ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, disjointPairsFour_apply]
  fin_cases j <;> norm_num

/-- The information matrix of `disjointPairsFour` satisfies $M^2 = 4 M$. -/
theorem disjointPairsFour_transpose_mul_sq :
    (disjointPairsFourᵀ * disjointPairsFour) ^ 2 =
      (4 : ℝ) • (disjointPairsFourᵀ * disjointPairsFour) := by
  have hmul : disjointPairsFourᵀ * disjointPairsFour =
      (2 : ℝ) • Matrix.groupBlockMatrix (Prod.fst : Fin 2 × Fin 2 → Fin 2) ℝ := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      disjointPairsFour_apply, Matrix.smul_apply, Matrix.groupBlockMatrix_apply, smul_eq_mul]
    fin_cases i₁ <;> fin_cases a₁ <;> fin_cases i₂ <;> fin_cases a₂ <;> norm_num
  have hfib : ∀ i : Fin 2,
      (Finset.univ.filter fun e : Fin 2 × Fin 2 ↦ e.1 = i).card = 2 := by
    intro i; fin_cases i <;> decide
  rw [hmul, sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Matrix.groupBlockMatrix_mul_self (R := ℝ) hfib]
  simp only [smul_smul]
  norm_num

/-- Every strictly positive eigenvalue of `disjointPairsFourᵀ * disjointPairsFour` equals `4`
(strictly greater than the positive eigenvalue `2` of `kTwoTwoIncidence * kTwoTwoIncidenceᵀ`). -/
theorem disjointPairsFour_pos_eigenvalue_eq_four {v : Fin 2 × Fin 2 → ℝ} {θ : ℝ}
    (hv : v ≠ 0) (hθ : 0 < θ)
    (heig : (disjointPairsFourᵀ * disjointPairsFour) *ᵥ v = θ • v) :
    θ = 4 := by
  let M := disjointPairsFourᵀ * disjointPairsFour
  have hsq : (M ^ 2) *ᵥ v = (θ * θ) • v := by
    rw [sq, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]
  have h4 : (M ^ 2) *ᵥ v = (4 * θ) • v := by
    rw [disjointPairsFour_transpose_mul_sq, Matrix.smul_mulVec, heig, smul_smul]
  have hdiff : (θ * θ - 4 * θ) • v = 0 := by
    rw [sub_smul, ← hsq, ← h4, sub_self]
  have hcoeff : θ * θ - 4 * θ = 0 := (smul_eq_zero.mp hdiff).resolve_right hv
  nlinarith

/-- Every strictly positive entry in the Hermitian eigenvalue spectrum of
`disjointPairsFourᵀ * disjointPairsFour` equals `4 > 2`. -/
theorem disjointPairsFour_hermitian_pos_eigenvalue_eq_four (i : Fin 2 × Fin 2)
    (hpos : 0 < (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_transpose_mul disjointPairsFour)).eigenvalues i) :
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_transpose_mul disjointPairsFour)).eigenvalues i = 4 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_transpose_mul disjointPairsFour)
  have hne : (⇑(hH.eigenvectorBasis i) : Fin 2 × Fin 2 → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  exact disjointPairsFour_pos_eigenvalue_eq_four hne hpos (hH.mulVec_eigenvectorBasis i)

/-- Under the reduced information matrix `cMatrix _ 2`, `disjointPairsFour` has minimum contrast
eigenvalue `0`, strictly worse than `kTwoTwoIncidenceᵀ` (`1`). -/
theorem contrastMinEigenvalue_cMatrix_disjointPairsFour_lt :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix disjointPairsFour 2)
        (BlockDesign.isSymm_cMatrix disjointPairsFour 2) = 0 ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix disjointPairsFour 2)
          (BlockDesign.isSymm_cMatrix disjointPairsFour 2) <
        BlockDesign.contrastMinEigenvalue
          (BlockDesign.cMatrix BlockDesign.kTwoTwoIncidenceᵀ 2)
          (BlockDesign.isSymm_cMatrix BlockDesign.kTwoTwoIncidenceᵀ 2) := by
  have hge : 0 ≤ BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix disjointPairsFour 2)
      (BlockDesign.isSymm_cMatrix disjointPairsFour 2) :=
    BlockDesign.contrastMinEigenvalue_nonneg_of_posSemidef _ _ fun w _ ↦
      BlockDesign.dotProduct_cMatrix_mulVec_nonneg isZeroOneMatrix_disjointPairsFour
        (fun j ↦ (row_sum_disjointPairsFour j).le) (by decide) w
  let w : Fin 2 × Fin 2 → ℝ := fun e ↦ if e.1 = 0 then 1 else -1
  have hw0 : w ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (0, 0)
    simp [w] at h0
  have hsum : ∑ e : Fin 2 × Fin 2, w e = 0 := by
    rw [Fintype.sum_prod_type]
    simp [w, Fin.sum_univ_two]
  have hker : BlockDesign.cMatrix disjointPairsFour 2 *ᵥ w = 0 := by
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, BlockDesign.cMatrix_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_four, disjointPairsFour_apply, Pi.zero_apply]
    fin_cases a <;> fin_cases b <;> simp [w] <;> norm_num
  have hle : BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix disjointPairsFour 2)
      (BlockDesign.isSymm_cMatrix disjointPairsFour 2) ≤ 0 :=
    BlockDesign.contrastMinEigenvalue_nonpos_of_exists_contrast_ker _ _ ⟨w, hw0, hsum, hker⟩
  have heq : BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix disjointPairsFour 2)
      (BlockDesign.isSymm_cMatrix disjointPairsFour 2) = 0 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [heq, BlockDesign.contrastMinEigenvalue_cMatrix_kTwoTwoIncidence]
  norm_num

/-! #### Part (c): Failure when omitting constant block size `k` from `Ω` or `SBBD*` -/

/-- A $4 \times 4$ $\{0, 1\}$-design with total weight $8 = 4 \cdot 2$ and unequal block sizes
$(4, 4, 0, 0)$. -/
def unequalBlocksFour : Matrix (Fin 4) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun j _ ↦ if j.val < 2 then 1 else 0

/-- Definitional unfolding of `unequalBlocksFour`. -/
lemma unequalBlocksFour_def :
    unequalBlocksFour = Matrix.of fun j _ ↦ if j.val < 2 then 1 else 0 := rfl

/-- Entrywise evaluation of `unequalBlocksFour`. -/
@[simp, grind =]
lemma unequalBlocksFour_apply (j : Fin 4) (e : Fin 2 × Fin 2) :
    unequalBlocksFour j e = if j.val < 2 then 1 else 0 := rfl

/-- `unequalBlocksFour` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_unequalBlocksFour : AssociationScheme.IsZeroOneMatrix unequalBlocksFour :=
  fun j _ ↦ by fin_cases j <;> simp

/-- `unequalBlocksFour` has total incidence weight `8` (same as $4 \times 2$ for
`kTwoTwoIncidenceᵀ`). -/
lemma sum_unequalBlocksFour : ∑ j : Fin 4, ∑ e : Fin 2 × Fin 2, unequalBlocksFour j e = 8 := by
  rw [Fin.sum_univ_four]
  simp
  norm_num

private def fin22FstContrast : Fin 2 × Fin 2 → ℝ := fun e ↦ if e.1 = 0 then 1 else -1

private lemma contrastMinEigenvalue_le_of_fin22FstContrast
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (hA : A.IsSymm) (c : ℝ)
    (heig : A *ᵥ fin22FstContrast = c • fin22FstContrast) :
    BlockDesign.contrastMinEigenvalue A hA ≤ c := by
  have hw₀ : fin22FstContrast ≠ 0 := fun h ↦ by
    have hv := congr_fun h (0, 0)
    simp [fin22FstContrast] at hv
  have hsum₀ : ∑ e : Fin 2 × Fin 2, fin22FstContrast e = 0 := by
    rw [Fintype.sum_prod_type]
    simp [fin22FstContrast, Fin.sum_univ_two]
  exact BlockDesign.contrastMinEigenvalue_le_of_eigenvector A hA hw₀ hsum₀ heig

private lemma unequalBlocksFour_cMatrix_mulVec {w : Fin 2 × Fin 2 → ℝ}
    (hw : ∑ e : Fin 2 × Fin 2, w e = 0) :
    BlockDesign.cMatrix unequalBlocksFour 2 *ᵥ w = (2 : ℝ) • w := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, BlockDesign.cMatrix_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_four, unequalBlocksFour_apply, Pi.smul_apply, smul_eq_mul] at *
  fin_cases a <;> fin_cases b <;> norm_num <;> linarith

private lemma unequalBlocksFour_genCMatrix_mulVec {w : Fin 2 × Fin 2 → ℝ}
    (hw : ∑ e : Fin 2 × Fin 2, w e = 0) :
    BlockDesign.genCMatrix unequalBlocksFour *ᵥ w = (2 : ℝ) • w := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, BlockDesign.genCMatrix_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_four, unequalBlocksFour_apply, Pi.smul_apply, smul_eq_mul] at *
  fin_cases a <;> fin_cases b <;> norm_num <;> linarith

/-- Both `cMatrix unequalBlocksFour 2` and `genCMatrix unequalBlocksFour` have minimum contrast
eigenvalue equal to `2`. -/
theorem contrastMinEigenvalue_unequalBlocksFour :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix unequalBlocksFour 2)
        (BlockDesign.isSymm_cMatrix unequalBlocksFour 2) = 2 ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix unequalBlocksFour)
        (BlockDesign.isSymm_genCMatrix unequalBlocksFour) = 2 := by
  have hsum₀ : ∑ e : Fin 2 × Fin 2, fin22FstContrast e = 0 := by
    rw [Fintype.sum_prod_type]
    simp [fin22FstContrast, Fin.sum_univ_two]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact contrastMinEigenvalue_le_of_fin22FstContrast _ _ 2
      (unequalBlocksFour_cMatrix_mulVec hsum₀)
  · exact BlockDesign.le_contrastMinEigenvalue_of_forall_dotProduct _ _ (by decide) fun w _ hw ↦ by
      rw [unequalBlocksFour_cMatrix_mulVec hw, dotProduct_smul, smul_eq_mul]
  · exact contrastMinEigenvalue_le_of_fin22FstContrast _ _ 2
      (unequalBlocksFour_genCMatrix_mulVec hsum₀)
  · exact BlockDesign.le_contrastMinEigenvalue_of_forall_dotProduct _ _ (by decide) fun w _ hw ↦ by
      rw [unequalBlocksFour_genCMatrix_mulVec hw, dotProduct_smul, smul_eq_mul]

/-- `kTwoTwoIncidenceᵀ` is a GDD-type $\mathrm{SBBD}^*(2, 2, 4; (2, 0, 1, 1))$ whose generalized
information matrix equals `cMatrix _ 2` and has minimum contrast eigenvalue `1`. -/
theorem isGDDTypeSBBDStar_and_genCMatrix_kTwoTwoIncidence :
    IsGDDTypeSBBDStar (BlockDesign.kTwoTwoIncidenceᵀ) 2 0 1 1 ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix BlockDesign.kTwoTwoIncidenceᵀ)
        (BlockDesign.isSymm_genCMatrix BlockDesign.kTwoTwoIncidenceᵀ) = 1 := by
  refine ⟨isGDDTypeSBBDStar_of_isGroupDivisibleDesign
    BlockDesign.isSemiregularGDD_kTwoTwoIncidence.1, ?_⟩
  have hblock : ∀ j : Fin 2 × Fin 2,
      ∑ e : Fin 2 × Fin 2, BlockDesign.kTwoTwoIncidenceᵀ j e = (2 : ℕ) := fun j ↦ by
    simpa [Matrix.transpose_apply] using BlockDesign.isSemiregularGDD_kTwoTwoIncidence.1.col_sum j
  have hceq : BlockDesign.cMatrix BlockDesign.kTwoTwoIncidenceᵀ 2 =
      BlockDesign.genCMatrix BlockDesign.kTwoTwoIncidenceᵀ :=
    BlockDesign.cMatrix_eq_genCMatrix hblock
  simp_rw [← hceq]
  exact BlockDesign.contrastMinEigenvalue_cMatrix_kTwoTwoIncidence

/-- Erratum 3(c) competitor-class disproof: `unequalBlocksFour` (same $4 \times 4$ shape and $8$
ones as `kTwoTwoIncidenceᵀ`, but unequal block sizes) strictly beats `kTwoTwoIncidenceᵀ` on both
`cMatrix _ 2` and `genCMatrix` ($1 < 2$). -/
theorem unequalBlocksFour_beats_kTwoTwoIncidence :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix BlockDesign.kTwoTwoIncidenceᵀ 2)
        (BlockDesign.isSymm_cMatrix BlockDesign.kTwoTwoIncidenceᵀ 2) <
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix unequalBlocksFour 2)
        (BlockDesign.isSymm_cMatrix unequalBlocksFour 2) ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix BlockDesign.kTwoTwoIncidenceᵀ)
        (BlockDesign.isSymm_genCMatrix BlockDesign.kTwoTwoIncidenceᵀ) <
      BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix unequalBlocksFour)
        (BlockDesign.isSymm_genCMatrix unequalBlocksFour) := by
  have h1 := BlockDesign.contrastMinEigenvalue_cMatrix_kTwoTwoIncidence
  have h2 := isGDDTypeSBBDStar_and_genCMatrix_kTwoTwoIncidence.2
  have h3 := contrastMinEigenvalue_unequalBlocksFour
  exact ⟨by linarith, by linarith⟩

/-- Non-constant-block-size GDD-type $\mathrm{SBBD}^*(2, 2, 6; (3, 1, 2, 2))$ ($\lambda_2 =
\lambda_1 + 1$) with block sizes $(4, 2, 2, 2, 2, 0)$ and total weight $12 = 6 \cdot 2$: blocks
$\{0, 1, 2, 3\}$, $\{0, 2\}$, $\{1, 3\}$, $\{0, 3\}$, $\{1, 2\}$, $\emptyset$ under
$(0, 0) \mapsto 0, (0, 1) \mapsto 1, (1, 0) \mapsto 2, (1, 1) \mapsto 3$. -/
def ex6UnequalSBBD : Matrix (Fin 6) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun b e ↦ match b, e with
    | 0, _ => 1
    | 1, (0, 0) | 1, (1, 0) => 1
    | 2, (0, 1) | 2, (1, 1) => 1
    | 3, (0, 0) | 3, (1, 1) => 1
    | 4, (0, 1) | 4, (1, 0) => 1
    | _, _ => 0

/-- Definitional unfolding of `ex6UnequalSBBD`. -/
lemma ex6UnequalSBBD_def :
    ex6UnequalSBBD = Matrix.of fun b e ↦ match b, e with
      | 0, _ => 1
      | 1, (0, 0) | 1, (1, 0) => 1
      | 2, (0, 1) | 2, (1, 1) => 1
      | 3, (0, 0) | 3, (1, 1) => 1
      | 4, (0, 1) | 4, (1, 0) => 1
      | _, _ => 0 := rfl

/-- `ex6UnequalSBBD` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_ex6UnequalSBBD : AssociationScheme.IsZeroOneMatrix ex6UnequalSBBD :=
  fun b ⟨i, j⟩ ↦ by fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [ex6UnequalSBBD]

/-- `ex6UnequalSBBD` has total incidence weight `12 = 6 * 2`. -/
lemma sum_ex6UnequalSBBD : ∑ b : Fin 6, ∑ e : Fin 2 × Fin 2, ex6UnequalSBBD b e = 12 := by
  rw [Fin.sum_univ_six]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [ex6UnequalSBBD]

/-- `ex6UnequalSBBD` realizes a non-constant-block-size GDD-type $\mathrm{SBBD}^*(2, 2, 6;
(3, 1, 2, 2))$ with $\lambda_2 = \lambda_1 + 1$. -/
theorem isGDDTypeSBBDStar_ex6UnequalSBBD : IsGDDTypeSBBDStar ex6UnequalSBBD 3 1 2 2 := by
  refine ⟨⟨isZeroOneMatrix_ex6UnequalSBBD, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six, ex6UnequalSBBD] <;> norm_num
  · intro i j j' hjj'
    fin_cases i <;> fin_cases j <;> fin_cases j' <;>
      simp_all [Matrix.mul_apply, Fin.sum_univ_six, ex6UnequalSBBD]
  · intro i i' hii' j
    fin_cases i <;> fin_cases i' <;> fin_cases j <;>
      simp_all [Matrix.mul_apply, Fin.sum_univ_six, ex6UnequalSBBD] <;> norm_num
  · intro i i' hii' j j' hjj'
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      simp_all [Matrix.mul_apply, Fin.sum_univ_six, ex6UnequalSBBD] <;> norm_num

/-- `genCMatrix ex6UnequalSBBD` and `cMatrix ex6UnequalSBBD 2` both have minimum contrast
eigenvalue equal to `2`. -/
theorem contrastMinEigenvalue_ex6UnequalSBBD :
    BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix ex6UnequalSBBD)
        (BlockDesign.isSymm_genCMatrix ex6UnequalSBBD) = 2 ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix ex6UnequalSBBD 2)
        (BlockDesign.isSymm_cMatrix ex6UnequalSBBD 2) = 2 := by
  let w₀ : Fin 2 × Fin 2 → ℝ := fun e ↦ if e.1 = 0 ∧ e.2 = 0 then 1 else
    if e.1 = 0 ∧ e.2 = 1 then -1 else 0
  have hw₀ : w₀ ≠ 0 := fun h ↦ by
    have hv := congr_fun h (0, 0)
    simp [w₀] at hv
  have hsum₀ : ∑ e : Fin 2 × Fin 2, w₀ e = 0 := by
    rw [Fintype.sum_prod_type]; simp [w₀, Fin.sum_univ_two]
  have heig_gen : BlockDesign.genCMatrix ex6UnequalSBBD *ᵥ w₀ = (2 : ℝ) • w₀ := by
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, BlockDesign.genCMatrix_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> norm_num [w₀, ex6UnequalSBBD]
  have heig_c : BlockDesign.cMatrix ex6UnequalSBBD 2 *ᵥ w₀ = (2 : ℝ) • w₀ := by
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, BlockDesign.cMatrix_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> norm_num [w₀, ex6UnequalSBBD]
  have hge_gen : (2 : ℝ) ≤ BlockDesign.contrastMinEigenvalue
      (BlockDesign.genCMatrix ex6UnequalSBBD)
      (BlockDesign.isSymm_genCMatrix ex6UnequalSBBD) := by
    refine BlockDesign.le_contrastMinEigenvalue_of_forall_dotProduct _ _ (by decide) fun w _ hw ↦ ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hw
    have hquad : w ⬝ᵥ (BlockDesign.genCMatrix ex6UnequalSBBD *ᵥ w) - 2 * (w ⬝ᵥ w) =
        (w (0, 0) + w (0, 1)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, BlockDesign.genCMatrix_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_six]
      norm_num [ex6UnequalSBBD]
      have h11 : w (1, 1) = -(w (0, 0) + w (0, 1) + w (1, 0)) := by linarith
      rw [h11]; ring
    linarith [sq_nonneg (w (0, 0) + w (0, 1))]
  have hge_c : (2 : ℝ) ≤ BlockDesign.contrastMinEigenvalue
      (BlockDesign.cMatrix ex6UnequalSBBD 2)
      (BlockDesign.isSymm_cMatrix ex6UnequalSBBD 2) := by
    refine BlockDesign.le_contrastMinEigenvalue_of_forall_dotProduct _ _ (by decide) fun w _ hw ↦ ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hw
    have hquad : w ⬝ᵥ (BlockDesign.cMatrix ex6UnequalSBBD 2 *ᵥ w) - 2 * (w ⬝ᵥ w) =
        (w (0, 0) + w (0, 1)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, BlockDesign.cMatrix_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_six]
      norm_num [ex6UnequalSBBD]
      have h11 : w (1, 1) = -(w (0, 0) + w (0, 1) + w (1, 0)) := by linarith
      rw [h11]; ring
    linarith [sq_nonneg (w (0, 0) + w (0, 1))]
  refine ⟨le_antisymm ?_ hge_gen, le_antisymm ?_ hge_c⟩
  · exact BlockDesign.contrastMinEigenvalue_le_of_eigenvector _ _ hw₀ hsum₀ heig_gen
  · exact BlockDesign.contrastMinEigenvalue_le_of_eigenvector _ _ hw₀ hsum₀ heig_c

/-- A $6 \times 4$ $\{0, 1\}$-design with total weight $12 = 6 \cdot 2$ consisting of $3$ blocks of
size $4$ and $3$ empty blocks. -/
def unequalBlocksSix : Matrix (Fin 6) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun b _ ↦ if b.val < 3 then 1 else 0

/-- Definitional unfolding of `unequalBlocksSix`. -/
lemma unequalBlocksSix_def :
    unequalBlocksSix = Matrix.of fun b _ ↦ if b.val < 3 then 1 else 0 := rfl

/-- Entrywise evaluation of `unequalBlocksSix`. -/
@[simp, grind =]
lemma unequalBlocksSix_apply (b : Fin 6) (e : Fin 2 × Fin 2) :
    unequalBlocksSix b e = if b.val < 3 then 1 else 0 := rfl

/-- `unequalBlocksSix` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_unequalBlocksSix : AssociationScheme.IsZeroOneMatrix unequalBlocksSix :=
  fun b _ ↦ by fin_cases b <;> simp

/-- `unequalBlocksSix` has total incidence weight `12 = 6 * 2`. -/
lemma sum_unequalBlocksSix : ∑ b : Fin 6, ∑ e : Fin 2 × Fin 2, unequalBlocksSix b e = 12 := by
  rw [Fin.sum_univ_six]
  simp
  norm_num

private lemma unequalBlocksSix_genCMatrix_mulVec {w : Fin 2 × Fin 2 → ℝ}
    (hw : ∑ e : Fin 2 × Fin 2, w e = 0) :
    BlockDesign.genCMatrix unequalBlocksSix *ᵥ w = (3 : ℝ) • w := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, BlockDesign.genCMatrix_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_six, unequalBlocksSix_apply, Pi.smul_apply, smul_eq_mul] at *
  fin_cases a <;> fin_cases b <;> norm_num <;> linarith

private lemma unequalBlocksSix_cMatrix_mulVec {w : Fin 2 × Fin 2 → ℝ}
    (hw : ∑ e : Fin 2 × Fin 2, w e = 0) :
    BlockDesign.cMatrix unequalBlocksSix 2 *ᵥ w = (3 : ℝ) • w := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, BlockDesign.cMatrix_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_six, unequalBlocksSix_apply, Pi.smul_apply, smul_eq_mul] at *
  fin_cases a <;> fin_cases b <;> norm_num <;> linarith

/-- Both `genCMatrix unequalBlocksSix` and `cMatrix unequalBlocksSix 2` have minimum contrast
eigenvalue equal to `3`. -/
theorem contrastMinEigenvalue_unequalBlocksSix :
    BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix unequalBlocksSix)
        (BlockDesign.isSymm_genCMatrix unequalBlocksSix) = 3 ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix unequalBlocksSix 2)
        (BlockDesign.isSymm_cMatrix unequalBlocksSix 2) = 3 := by
  have hsum₀ : ∑ e : Fin 2 × Fin 2, fin22FstContrast e = 0 := by
    rw [Fintype.sum_prod_type]
    simp [fin22FstContrast, Fin.sum_univ_two]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact contrastMinEigenvalue_le_of_fin22FstContrast _ _ 3
      (unequalBlocksSix_genCMatrix_mulVec hsum₀)
  · exact BlockDesign.le_contrastMinEigenvalue_of_forall_dotProduct _ _ (by decide) fun w _ hw ↦ by
      rw [unequalBlocksSix_genCMatrix_mulVec hw, dotProduct_smul, smul_eq_mul]
  · exact contrastMinEigenvalue_le_of_fin22FstContrast _ _ 3
      (unequalBlocksSix_cMatrix_mulVec hsum₀)
  · exact BlockDesign.le_contrastMinEigenvalue_of_forall_dotProduct _ _ (by decide) fun w _ hw ↦ by
      rw [unequalBlocksSix_cMatrix_mulVec hw, dotProduct_smul, smul_eq_mul]

/-- Erratum 3(c) $\mathrm{SBBD}^*$ disproof: even though `ex6UnequalSBBD` is a GDD-type
$\mathrm{SBBD}^*(2, 2, 6; (3, 1, 2, 2))$ with $\lambda_2 = \lambda_1 + 1$ and $12 = 6 \cdot 2$
ones, omitting constant block size allows `unequalBlocksSix` (same $6 \times 4$ shape and $12$
ones) to strictly outperform it ($2 < 3$) on both `genCMatrix` and `cMatrix _ 2`. -/
theorem unequalBlocksSix_beats_ex6UnequalSBBD :
    BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix ex6UnequalSBBD)
        (BlockDesign.isSymm_genCMatrix ex6UnequalSBBD) <
      BlockDesign.contrastMinEigenvalue (BlockDesign.genCMatrix unequalBlocksSix)
        (BlockDesign.isSymm_genCMatrix unequalBlocksSix) ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix ex6UnequalSBBD 2)
        (BlockDesign.isSymm_cMatrix ex6UnequalSBBD 2) <
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix unequalBlocksSix 2)
        (BlockDesign.isSymm_cMatrix unequalBlocksSix 2) := by
  have h1 := contrastMinEigenvalue_ex6UnequalSBBD
  have h2 := contrastMinEigenvalue_unequalBlocksSix
  exact ⟨by linarith, by linarith⟩

end Erratum3

/-! ### Section 3: Geometric GDD Constructions and Complement GDDs -/

section GeometricConstructions

/-- Partitioning a $(v, k, 1)$-BIBD into $m$ groups of size $g \ge 2$ whose blocks intersect
each group in $0$, $1$, or $k$ points and removing blocks contained in a single group produces a
$\mathrm{GD}_{0, 1}(k, g; v)$ with replication number $(v - g) / (k - 1)$. -/
theorem isGDD_of_bibdPartition {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {B : Finset (Finset V)} {g_map : V → ι} {v k m g : ℕ}
    (hB : B.IsBIBD v k 1) (hk : 2 ≤ k) (hm : Fintype.card ι = m) (hg : 2 ≤ g)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : V ↦ g_map x = i).card = g)
    (hinter : ∀ β ∈ B, ∀ i : ι, (β.filter fun x ↦ g_map x = i).card = 0 ∨
      (β.filter fun x ↦ g_map x = i).card = 1 ∨ (β.filter fun x ↦ g_map x = i).card = k) :
    let B' := B.filter fun β ↦ ¬ ∃ i : ι, ∀ x ∈ β, g_map x = i
    (k - 1 ∣ v - g) ∧
      BlockDesign.IsGroupDivisibleDesign g_map (BlockDesign.incidenceMatrix (fun b : B' ↦ b.1))ᵀ
        ((v - g) / (k - 1)) k 0 1 m g :=
  BlockDesign.isGroupDivisibleDesign_of_isBIBD_partition hB hk hm hg hfib hinter

/-- Every BIBD $(0, 1, k)$-partition GDD with $m \ge 1$ and $k \ge 2$ is E-optimal. -/
theorem isGDD_of_bibdPartition_eOptimal {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {B : Finset (Finset V)} {g_map : V → ι} {v k m g : ℕ}
    (hB : B.IsBIBD v k 1) (hk : 2 ≤ k) (hm : Fintype.card ι = m) (hm1 : 1 ≤ m) (hg : 2 ≤ g)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : V ↦ g_map x = i).card = g)
    (hinter : ∀ β ∈ B, ∀ i : ι, (β.filter fun x ↦ g_map x = i).card = 0 ∨
      (β.filter fun x ↦ g_map x = i).card = 1 ∨ (β.filter fun x ↦ g_map x = i).card = k)
    {b' : Type*} [Fintype b'] (X' : Matrix b' V ℝ)
    (hzo : AssociationScheme.IsZeroOneMatrix X') (hblock' : ∀ j : b', ∑ x : V, X' j x = k)
    (hcard : Fintype.card b' * k =
      (B.filter fun β ↦ ¬ ∃ i : ι, ∀ x ∈ β, g_map x = i).card * k) :
    let B' := B.filter fun β ↦ ¬ ∃ i : ι, ∀ x ∈ β, g_map x = i
    let M := BlockDesign.incidenceMatrix (fun b : B' ↦ b.1)
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' k) (BlockDesign.isSymm_cMatrix X' k) ≤
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix M k)
        (BlockDesign.isSymm_cMatrix M k) := by
  intro B' M
  have hB'_eq : B' = @Finset.filter (Finset V) (fun β ↦ ¬ ∃ i : ι, ∀ x ∈ β, g_map x = i)
      (Classical.decPred _) B := by
    ext β; simp [B']
  have hgdd : BlockDesign.IsGroupDivisibleDesign g_map Mᵀ ((v - g) / (k - 1)) k 0 1 m g := by
    dsimp only [M]
    rw [hB'_eq]
    convert (isGDD_of_bibdPartition hB hk hm hg hfib hinter).2
  have hcard' : Fintype.card b' * k = Fintype.card B' * k := by
    rw [Fintype.card_coe]
    exact hcard
  have hopt := hgdd.eOptimal_cMatrix hm1 hk rfl X' hzo hblock' hcard'
  change BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' k)
      (BlockDesign.isSymm_cMatrix X' k) ≤
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix Mᵀᵀ k)
      (BlockDesign.isSymm_cMatrix Mᵀᵀ k) at hopt
  rwa [Matrix.transpose_transpose] at hopt

/-- The points and lines of $\mathrm{PG}(n, q)$ over a finite field $F$ of order $q$ form a
$\bigl((q^{n+1} - 1) / (q - 1), q + 1, 1\bigr)$-BIBD. -/
theorem pg_lines_isBIBD (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] {n : ℕ} (hdim : Module.finrank F V = n + 1) :
    let q := Fintype.card F
    (Projectivization.lines F V).IsBIBD ((q ^ (n + 1) - 1) / (q - 1)) (q + 1) 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcard : Fintype.card (ℙ F V) = (Fintype.card F ^ (n + 1) - 1) / (Fintype.card F - 1) := by
    rw [Projectivization.card_eq_geomSum, hdim, BlockDesign.sum_range_eq_pow_sub_one_div hq]
  simpa [hcard] using Projectivization.isBIBD_lines (F := F) (V := V)

/-- Segre's theorem for projective spreads: $\mathrm{PG}(n, F)$ admits a $t$-spread if and only if
$(t + 1) \mid (n + 1)$. -/
theorem pg_isSpread_iff_dvd (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {n t : ℕ} (hdim : Module.finrank F V = n + 1) :
    (∃ S : Set (Submodule F V), Projectivization.IsSpread (t + 1) S) ↔ t + 1 ∣ n + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hdim
  simpa [hdim] using Projectivization.exists_isSpread_iff_dvd_finrank (F := F) (V := V)
    (t := t + 1) (by omega)

/-- For every prime power $q$, $t \ge 1$, and $(t + 1) \mid (n + 1)$, partitioning
$\mathrm{PG}(n, q)$ along a $t$-spread produces a
$\mathrm{GD}_{0, 1}(q + 1, (q^{t+1} - 1)/(q - 1); (q^{n+1} - 1)/(q - 1))$. -/
theorem exists_gdd_pgSpread {q n t : ℕ} (hq : IsPrimePow q) (ht : 1 ≤ t) (hdvd : t + 1 ∣ n + 1) :
    let v := (q ^ (n + 1) - 1) / (q - 1)
    let g := (q ^ (t + 1) - 1) / (q - 1)
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ) (r m : ℕ),
      Fintype.card X = v ∧ m * g = v ∧ r * q = v - g ∧
      BlockDesign.IsGroupDivisibleDesign gp Mᵀ r (q + 1) 0 1 m g := by
  obtain ⟨X, ι, B, _, _, _, _, gp, M, r, m, hcard, hm, hr, hgdd⟩ :=
    BlockDesign.exists_isGroupDivisibleDesign_pg_spread hq ht hdvd
  rw [BlockDesign.sum_range_eq_pow_sub_one_div hq.two_le] at hcard
  rw [BlockDesign.sum_range_eq_pow_sub_one_div hq.two_le] at hm hr hgdd
  exact ⟨X, ι, B, inferInstance, inferInstance, inferInstance, inferInstance,
    gp, M, r, m, hcard, hm.trans hcard, hr.trans (by rw [hcard]), hgdd⟩

/-- The points and affine lines of $\mathrm{AG}(n, q)$ over a finite field $F$ of order $q$ form a
$(q^n, q, 1)$-BIBD for $n \ge 1$. -/
theorem ag_lines_isBIBD (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F V = n) :
    (Finset.affineLines F V).IsBIBD (Fintype.card F ^ n) (Fintype.card F) 1 := by
  have hcard : Fintype.card V = Fintype.card F ^ n := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hdim]
  have h1 : 1 ≤ Module.finrank F V := by omega
  simpa [hcard] using Finset.isBIBD_affineLines (F := F) (V := V) h1

/-- For any prime power $q$ and $1 \le t < n$, partitioning $\mathrm{AG}(n, q)$ by a parallel class
of $t$-flats yields a $\mathrm{GD}_{0, 1}(q, q^t; q^n)$. -/
theorem exists_gdd_agParallel {q n t : ℕ} (hq : IsPrimePow q) (ht : 1 ≤ t) (htn : t < n) :
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ),
      Fintype.card X = q ^ n ∧ (q - 1 ∣ q ^ n - q ^ t) ∧
      BlockDesign.IsGroupDivisibleDesign gp Mᵀ ((q ^ n - q ^ t) / (q - 1)) q 0 1
        (q ^ (n - t)) (q ^ t) :=
  BlockDesign.exists_isGroupDivisibleDesign_ag_parallel hq ht htn

/-- For every prime power $q$, there exists an orthogonal-array $\mathrm{GD}_{0, 1}(q + 1, q;
q(q + 1))$. -/
theorem exists_gdd_oa {q : ℕ} (hq : IsPrimePow q) :
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ),
      Fintype.card X = q * (q + 1) ∧
      BlockDesign.IsGroupDivisibleDesign gp Mᵀ q (q + 1) 0 1 (q + 1) q :=
  BlockDesign.exists_isGroupDivisibleDesign_oa_of_isPrimePow hq

/-- Complement block family $\overline{\mathcal{B}} = \{ V \setminus B \mid B \in \mathcal{B} \}$.
-/
def complBlocks {B V : Type*} [Fintype V] [DecidableEq V] (blocks : B → Finset V) :
    B → Finset V :=
  fun b ↦ Finset.univ \ blocks b

/-- Definitional unfolding of `complBlocks`. -/
lemma complBlocks_def {B V : Type*} [Fintype V] [DecidableEq V] (blocks : B → Finset V) :
    complBlocks blocks = fun b ↦ Finset.univ \ blocks b := rfl

/-- Membership characterization for `complBlocks`. -/
@[simp, grind =]
lemma mem_complBlocks_iff {B V : Type*} [Fintype V] [DecidableEq V]
    (blocks : B → Finset V) (b : B) (x : V) :
    x ∈ complBlocks blocks b ↔ x ∉ blocks b := by
  simp [complBlocks_def]

/-- Complementary design matrix $J_{B, V_1 \times V_2} - X$ on `(B, V₁ × V₂)`. -/
def complDesignMatrix {B V₁ V₂ : Type*} (X : Matrix B (V₁ × V₂) ℝ) : Matrix B (V₁ × V₂) ℝ :=
  Matrix.rectAllOnes B (V₁ × V₂) ℝ - X

/-- Definitional unfolding of `complDesignMatrix`. -/
lemma complDesignMatrix_def {B V₁ V₂ : Type*} (X : Matrix B (V₁ × V₂) ℝ) :
    complDesignMatrix X = Matrix.rectAllOnes B (V₁ × V₂) ℝ - X := rfl

/-- Entrywise evaluation of `complDesignMatrix`. -/
@[simp, grind =]
lemma complDesignMatrix_apply {B V₁ V₂ : Type*} (X : Matrix B (V₁ × V₂) ℝ)
    (b : B) (e : V₁ × V₂) :
    complDesignMatrix X b e = 1 - X b e := rfl

/-- `complDesignMatrix` is the transpose of `BlockDesign.complIncidence Xᵀ`. -/
lemma complDesignMatrix_eq_complIncidence_transpose {B V₁ V₂ : Type*}
    (X : Matrix B (V₁ × V₂) ℝ) :
    complDesignMatrix X = (BlockDesign.complIncidence Xᵀ)ᵀ := by
  ext b e; rfl

/-- The transpose of `complDesignMatrix X` equals `BlockDesign.complIncidence Xᵀ`. -/
lemma complDesignMatrix_transpose_eq_complIncidence {B V₁ V₂ : Type*}
    (X : Matrix B (V₁ × V₂) ℝ) :
    (complDesignMatrix X)ᵀ = BlockDesign.complIncidence Xᵀ := by
  ext e b; rfl

/-- Taking set complements of blocks corresponds to `complDesignMatrix` of `designMatrix`. -/
theorem designMatrix_complBlocks_eq {B V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (blocks : B → Finset (V₁ × V₂)) :
    designMatrix (complBlocks blocks) = complDesignMatrix (designMatrix blocks) := by
  classical
  ext b e
  by_cases h : e ∈ blocks b <;> simp [h]

/-- Complement GDD theorem: the complementary incidence matrix `BlockDesign.complIncidence B`
forms a group divisible design with parameters
`(|b| - r, |X| - k; |b| + λ₁ - 2r, |b| + λ₂ - 2r; m, n)`. -/
theorem isGroupDivisibleDesign_compl {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b]
    [DecidableEq ι] {g : X → ι} {B : Matrix X b ℝ} {r k lam1 lam2 m n : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m n)
    (hm : 1 ≤ m) (hk : k ≤ Fintype.card X) (hlam2 : 2 * r ≤ Fintype.card b + lam2) :
    BlockDesign.IsGroupDivisibleDesign g (BlockDesign.complIncidence B)
      (Fintype.card b - r) (Fintype.card X - k)
      (Fintype.card b + lam1 - 2 * r) (Fintype.card b + lam2 - 2 * r) m n :=
  h.compl hm hk hlam2

/-- Complement GDD theorem when `2 ≤ m` and `Nonempty b`: all parameter bounds hold
automatically, and $r = k |b| / (m n)$. -/
theorem isGroupDivisibleDesign_compl_of_two_le {X ι b : Type*} [Fintype X] [Fintype ι]
    [Fintype b] [DecidableEq ι] {g : X → ι} {B : Matrix X b ℝ} {r k lam1 lam2 m n : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m n)
    (hm : 2 ≤ m) (hb : Nonempty b) :
    r = k * Fintype.card b / (m * n) ∧
      BlockDesign.IsGroupDivisibleDesign g (BlockDesign.complIncidence B)
        (Fintype.card b - r) (Fintype.card X - k)
        (Fintype.card b + lam1 - 2 * r) (Fintype.card b + lam2 - 2 * r) m n := by
  have hmn_pos : 0 < m * n := Nat.mul_pos (by omega) (by have := h.two_le_n; omega)
  have hr : r = k * Fintype.card b / (m * n) := by
    have hdc := h.double_count_mul
    rw [mul_comm k (Fintype.card b), ← hdc, mul_comm (m * n) r, Nat.mul_div_cancel _ hmn_pos]
  exact ⟨hr, h.compl_of_two_le hm hb⟩

/-- Complement concurrence relation: if $2 \le m$ and $\lambda_2 = \lambda_1 + 1$, then
$\lambda_2' = \lambda_1' + 1$ in $\mathbb{N}$ (guarded by $2r \le |b| + \lambda_1$). -/
theorem compl_lam2_eq_lam1_add_one {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b]
    [DecidableEq ι] {g : X → ι} {B : Matrix X b ℝ} {r k lam1 lam2 m n : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m n)
    (hm : 2 ≤ m) (hlam : lam2 = lam1 + 1) :
    Fintype.card b + lam2 - 2 * r = (Fintype.card b + lam1 - 2 * r) + 1 := by
  have hle : 2 * r ≤ Fintype.card b + lam1 := h.two_mul_r_le_card_add_lam₁ (by omega)
  omega

/-- E-optimality of the complement GDD: if $2 \le m$, `Nonempty b`, $\lambda_2 = \lambda_1 + 1$,
and $2 \le |X| - k$, then `BlockDesign.complIncidence B` is E-optimal among equiblock-sized
competitors of block size $|X| - k$ and weight $|b|(|X| - k)$. -/
theorem compl_eOptimal_cMatrix {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b]
    [DecidableEq ι] [DecidableEq X] {g : X → ι} {B : Matrix X b ℝ} {r k lam1 lam2 m n : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m n)
    (hm : 2 ≤ m) (hb : Nonempty b) (hlam : lam2 = lam1 + 1)
    (hk_compl : 2 ≤ Fintype.card X - k)
    {b' : Type*} [Fintype b'] (X' : Matrix b' X ℝ)
    (hzo : AssociationScheme.IsZeroOneMatrix X')
    (hblock' : ∀ j : b', ∑ x : X, X' j x = (Fintype.card X - k : ℕ))
    (hcard : Fintype.card b' * (Fintype.card X - k) = Fintype.card b * (Fintype.card X - k)) :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' (Fintype.card X - k))
        (BlockDesign.isSymm_cMatrix X' (Fintype.card X - k)) ≤
      BlockDesign.contrastMinEigenvalue
        (BlockDesign.cMatrix (BlockDesign.complIncidence B)ᵀ (Fintype.card X - k))
        (BlockDesign.isSymm_cMatrix (BlockDesign.complIncidence B)ᵀ (Fintype.card X - k)) := by
  have hc := h.compl_of_two_le hm hb
  have hlam' := compl_lam2_eq_lam1_add_one h hm hlam
  exact hc.eOptimal_cMatrix (by omega) hk_compl hlam' X' hzo hblock' hcard

end GeometricConstructions

/-! ### Section 4: `AG(n, q)` Hyperplane Parallel-Class Property and `AG(2, 3)` Witness -/

section AGHyperplanes

/-- Deleting the parallel class of hyperplanes determined by `φ₀ ≠ 0` in `AG(n, q)` (`n ≥ 2`)
produces a $\mathrm{GD}_{\lambda_1, \lambda_2}(q^{n-1}, q^{n-1}; q^n)$ with
$\lambda_1 = (q^{n-1} - q)/(q - 1)$, $\lambda_2 = (q^{n-1} - 1)/(q - 1)$, and
$\lambda_2 = \lambda_1 + 1$. -/
theorem ag_hyperplanes_isGDD {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    {φ₀ : Module.Dual F V} (hn : 2 ≤ Module.finrank F V) (hφ₀ : φ₀ ≠ 0) :
    let q := Fintype.card F
    let n := Module.finrank F V
    let lam1 := (q ^ (n - 1) - q) / (q - 1)
    let lam2 := (q ^ (n - 1) - 1) / (q - 1)
    lam2 = lam1 + 1 ∧
      BlockDesign.IsGroupDivisibleDesign φ₀
        (BlockDesign.incidenceMatrix
          (fun b : BlockDesign.agHyperplanesNonParallel F V φ₀ ↦ b.1))ᵀ
        ((q ^ n - q) / (q - 1)) (q ^ (n - 1)) lam1 lam2 q (q ^ (n - 1)) := by
  intro q n lam1 lam2
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hgdd := BlockDesign.isGroupDivisibleDesign_agHyperplanesNonParallel hn hφ₀
  have hrel := BlockDesign.sum_range_eq_sum_Ico_one_add_one (q := Fintype.card F) hn
  dsimp only at hgdd
  rw [BlockDesign.sum_Ico_one_eq_pow_sub_div hq (by omega)] at hgdd hrel
  rw [BlockDesign.sum_Ico_one_eq_pow_sub_div hq (by omega)] at hgdd
  rw [BlockDesign.sum_range_eq_pow_sub_one_div hq] at hgdd hrel
  exact ⟨hrel, hgdd⟩

/-- Prime-power existence theorem for the `AG(n, q)` hyperplane parallel-class construction
($n \ge 2$), with $q^n$ points, $N = q^2 \lambda_2$ blocks, $m = q$ groups of size $q^{n-1}$,
block size $k = q^{n-1}$, $r = (q^n - q)/(q - 1)$, $\lambda_1 = (q^{n-1} - q)/(q - 1)$,
$\lambda_2 = (q^{n-1} - 1)/(q - 1)$, and $\lambda_2 = \lambda_1 + 1$. -/
theorem exists_gdd_agHyperplane {q n : ℕ} (hq : IsPrimePow q) (hn : 2 ≤ n) :
    let lam1 := (q ^ (n - 1) - q) / (q - 1)
    let lam2 := (q ^ (n - 1) - 1) / (q - 1)
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ),
      Fintype.card X = q ^ n ∧
      Fintype.card B = q ^ 2 * lam2 ∧
      lam2 = lam1 + 1 ∧
      BlockDesign.IsGroupDivisibleDesign gp Mᵀ
        ((q ^ n - q) / (q - 1)) (q ^ (n - 1)) lam1 lam2 q (q ^ (n - 1)) := by
  obtain ⟨X, ι, B, _, _, _, _, gp, M, hcardX, hcardB, hrel, hgdd⟩ :=
    BlockDesign.exists_isGroupDivisibleDesign_ag_hyperplane hq hn
  have hq2 : 2 ≤ q := hq.two_le
  rw [BlockDesign.sum_range_eq_pow_sub_one_div hq2] at hcardB hrel hgdd
  rw [BlockDesign.sum_Ico_one_eq_pow_sub_div hq2 (by omega)] at hrel hgdd
  rw [BlockDesign.sum_Ico_one_eq_pow_sub_div hq2 (by omega)] at hgdd
  exact ⟨X, ι, B, inferInstance, inferInstance, inferInstance, inferInstance,
    gp, M, hcardX, hcardB, hrel, hgdd⟩

/-- Every `AG(n, q)` hyperplane parallel-class GDD ($q$ prime power, $n \ge 2$) is E-optimal. -/
theorem exists_gdd_agHyperplane_eOptimal {q n : ℕ} (hq : IsPrimePow q) (hn : 2 ≤ n) :
    let lam1 := (q ^ (n - 1) - q) / (q - 1)
    let lam2 := (q ^ (n - 1) - 1) / (q - 1)
    let r := (q ^ n - q) / (q - 1)
    let k := q ^ (n - 1)
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (_ : DecidableEq X) (gp : X → ι) (M : Matrix B X ℝ),
      Fintype.card X = q ^ n ∧
      Fintype.card B = q ^ 2 * lam2 ∧
      lam2 = lam1 + 1 ∧
      BlockDesign.IsGroupDivisibleDesign gp Mᵀ r k lam1 lam2 q k ∧
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix M k) (BlockDesign.isSymm_cMatrix M k) =
        ((r : ℝ) * ((k : ℝ) - 1) + lam1) / k ∧
      ∀ (b' : Type*) [Fintype b'] (X' : Matrix b' X ℝ),
        AssociationScheme.IsZeroOneMatrix X' →
        (∀ j : b', ∑ x : X, X' j x = k) →
        Fintype.card b' * k = Fintype.card B * k →
        BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' k)
            (BlockDesign.isSymm_cMatrix X' k) ≤
          BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix M k)
            (BlockDesign.isSymm_cMatrix M k) := by
  classical
  obtain ⟨X, ι, B, _, _, _, _, gp, M, hcardX, hcardB, hrel, hgdd⟩ :=
    exists_gdd_agHyperplane hq hn
  have hq2 : 2 ≤ q := hq.two_le
  have hk2 : 2 ≤ q ^ (n - 1) := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hmin := hgdd.contrastMinEigenvalue_cMatrix (by omega) (by omega) (by omega)
  simp only [Matrix.transpose_transpose] at hmin
  refine ⟨X, ι, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    gp, M, hcardX, hcardB, hrel, hgdd, hmin, fun b' _ X' hzo hblock' hcard' ↦ ?_⟩
  simpa [Matrix.transpose_transpose] using hgdd.eOptimal_cMatrix (by omega) hk2 hrel X' hzo hblock'
    hcard'

/-- Incidence matrix of the non-parallel affine lines in `AG(2, 3)` (`ZMod 3`) with respect to
the first-coordinate projection `LinearMap.proj 0`. -/
noncomputable def agTwoThreeHyperplaneMatrix :
    Matrix (BlockDesign.agHyperplanesNonParallel (ZMod 3) (Fin 2 → ZMod 3)
        (LinearMap.proj 0 : Module.Dual (ZMod 3) (Fin 2 → ZMod 3)))
      (Fin 2 → ZMod 3) ℝ :=
  BlockDesign.incidenceMatrix (fun b ↦ b.1)

/-- Definitional unfolding of `agTwoThreeHyperplaneMatrix`. -/
lemma agTwoThreeHyperplaneMatrix_def :
    agTwoThreeHyperplaneMatrix = BlockDesign.incidenceMatrix (fun b ↦ b.1) := rfl

/-- `agTwoThreeHyperplaneMatrixᵀ` is a $\mathrm{GD}_{0, 1}(3, 3; 9)$. -/
theorem isGroupDivisibleDesign_agTwoThreeHyperplane :
    BlockDesign.IsGroupDivisibleDesign
      (LinearMap.proj 0 : Module.Dual (ZMod 3) (Fin 2 → ZMod 3))
      agTwoThreeHyperplaneMatrixᵀ 3 3 0 1 3 3 :=
  BlockDesign.isGroupDivisibleDesign_agHyperplanesNonParallel_zmodThree_finTwo

/-- The `AG(2, 3)` hyperplane parallel-class design has $9$ blocks. -/
theorem card_blocks_agTwoThreeHyperplane :
    Fintype.card (BlockDesign.agHyperplanesNonParallel (ZMod 3) (Fin 2 → ZMod 3)
      (LinearMap.proj 0 : Module.Dual (ZMod 3) (Fin 2 → ZMod 3))) = 9 := by
  have hdc := isGroupDivisibleDesign_agTwoThreeHyperplane.double_count
  have hX : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    simp [ZMod.card]
  rw [hX] at hdc
  omega

/-- The `AG(2, 3)` $\mathrm{GD}_{0, 1}(3, 3; 9)$ witness has minimum contrast eigenvalue `2`. -/
theorem contrastMinEigenvalue_cMatrix_agTwoThreeHyperplane :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix agTwoThreeHyperplaneMatrix 3)
      (BlockDesign.isSymm_cMatrix agTwoThreeHyperplaneMatrix 3) = 2 := by
  have hmin := isGroupDivisibleDesign_agTwoThreeHyperplane.contrastMinEigenvalue_cMatrix
    (by decide) (by decide) (by decide)
  rw [Matrix.transpose_transpose] at hmin
  rw [hmin]
  norm_num

/-- The `AG(2, 3)` $\mathrm{GD}_{0, 1}(3, 3; 9)$ witness is E-optimal in $\Omega_{9, 9, 3}$. -/
theorem agTwoThreeHyperplane_eOptimal {b' : Type*} [Fintype b']
    (X' : Matrix b' (Fin 2 → ZMod 3) ℝ) (hzo : AssociationScheme.IsZeroOneMatrix X')
    (hblock' : ∀ j : b', ∑ x : Fin 2 → ZMod 3, X' j x = (3 : ℕ))
    (hcard : Fintype.card b' = 9) :
    BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix X' 3) (BlockDesign.isSymm_cMatrix X' 3) ≤
      BlockDesign.contrastMinEigenvalue (BlockDesign.cMatrix agTwoThreeHyperplaneMatrix 3)
        (BlockDesign.isSymm_cMatrix agTwoThreeHyperplaneMatrix 3) := by
  have hcard' : Fintype.card b' * 3 =
      Fintype.card (BlockDesign.agHyperplanesNonParallel (ZMod 3) (Fin 2 → ZMod 3)
        (LinearMap.proj 0 : Module.Dual (ZMod 3) (Fin 2 → ZMod 3))) * 3 := by
    rw [hcard, card_blocks_agTwoThreeHyperplane]
  simpa [Matrix.transpose_transpose] using
    isGroupDivisibleDesign_agTwoThreeHyperplane.eOptimal_cMatrix (by decide) (by decide) rfl
      X' hzo hblock' hcard'

end AGHyperplanes

end Papers.arxiv_2308_16402
