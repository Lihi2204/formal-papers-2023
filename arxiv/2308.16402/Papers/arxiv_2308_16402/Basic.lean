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

public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations of GDD-Type Spanning Bipartite Block Designs

Formalization of Sections 1–3 of Shoko Chisaki, Ryoh Fuji-Hara, and Nobuko Miyamoto,
*"GDD type Spanning Bipartite Block Designs"* (`arXiv:2308.16402`): spanning bipartite block
designs (SBBDs), their $\{0, 1\}$-valued design matrices and column-block submatrices, the
spanning condition, Kronecker decomposition of the information matrix $X^\top X$, Bose–Connor
parameter identities for group divisible designs (GDDs), GDD-to-$\mathrm{SBBD}^*$ and spanning-GDD
theorems, within-group permutation invariance, and the $9 \times 9$ running examples.

## Main declarations

- `Papers.arxiv_2308_16402.designMatrix`, `Papers.arxiv_2308_16402.submatrixX`: $\{0, 1\}$
  design matrix of a family of subgraphs of $K_{v_1, v_2}$ and its group submatrices $X_i$.
- `Papers.arxiv_2308_16402.IsSpanningBipartiteBlocks`,
  `Papers.arxiv_2308_16402.IsSpanningDesignMatrix`,
  `Papers.arxiv_2308_16402.isSpanningDesignMatrix_designMatrix_iff`: combinatorial and matrix
  spanning conditions and their equivalence.
- `Papers.arxiv_2308_16402.IsSBBDStar`, `Papers.arxiv_2308_16402.IsSBBD`,
  `Papers.arxiv_2308_16402.IsGDDTypeSBBDStar`, `Papers.arxiv_2308_16402.IsGDDTypeSBBD`,
  `Papers.arxiv_2308_16402.IsCombinatorialSBBD`,
  `Papers.arxiv_2308_16402.isSBBD_designMatrix_iff`: $\mathrm{SBBD}^*$ and $\mathrm{SBBD}$
  predicates, GDD-type restrictions ($\lambda_{21} = \lambda_{22}$), and combinatorial equivalence.
- `Papers.arxiv_2308_16402.IsSBBDStar.transpose_mul_eq_kronecker`,
  `Papers.arxiv_2308_16402.IsGDDTypeSBBDStar.transpose_mul_eq_kronecker`: Kronecker-product
  decomposition of the information matrix $X^\top X$.
- `Papers.arxiv_2308_16402.ex2DesignMatrix`,
  `Papers.arxiv_2308_16402.isGDDTypeSBBD_ex2DesignMatrix`,
  `Papers.arxiv_2308_16402.ex2DesignMatrix_transpose_mul`: $9 \times 9$ realization of a
  GDD-type $\mathrm{SBBD}(3, 3, 9; (6, 3, 4, 4))$.
- `Papers.arxiv_2308_16402.gdd_bose_connor_relations`,
  `Papers.arxiv_2308_16402.isGDDTypeSBBDStar_of_isGroupDivisibleDesign`,
  `Papers.arxiv_2308_16402.isGDDTypeSBBD_of_isGroupDivisibleDesign`: Bose–Connor parameter
  relations and GDD-to-$\mathrm{SBBD}^*$ / GDD-to-$\mathrm{SBBD}$ theorems.
- `Papers.arxiv_2308_16402.permuteGroupMatrix`,
  `Papers.arxiv_2308_16402.isGroupDivisibleDesign_permuteGroupMatrix`,
  `Papers.arxiv_2308_16402.isGroupDivisibleDesign_permuteGroupMatrix_transpose_mul`: within-group
  coordinate permutations preserving GDD parameters and $X^\top X$.
- `Papers.arxiv_2308_16402.ex3BeforeMatrix`, `Papers.arxiv_2308_16402.ex3AfterMatrix`,
  `Papers.arxiv_2308_16402.isGroupDivisibleDesign_ex3BeforeMatrix`,
  `Papers.arxiv_2308_16402.not_isSpanningDesignMatrix_ex3BeforeMatrix`,
  `Papers.arxiv_2308_16402.isGDDTypeSBBD_ex3AfterMatrix`: non-spanning $\mathrm{GD}_{3,4}(6, 3;
  9)$ and its cyclic $G_3$-permutation into a GDD-type $\mathrm{SBBD}(3, 3, 9; (6, 3, 4, 4))$.

## Source correspondence

- `GDD-SBBD.tex` (`arXiv:2308.16402`):
  - Section 1 (Introduction, items 1–5): `IsSpanningBipartiteBlocks`, `IsCombinatorialSBBD`,
    `isSBBD_designMatrix_iff`.
  - Section 2 (Design matrix, conditions (i)–(v), Kronecker formula):
    `designMatrix`, `submatrixX`, `IsSpanningDesignMatrix`,
    `isSpanningDesignMatrix_designMatrix_iff`, `IsSBBDStar`, `IsSBBD`, `IsGDDTypeSBBDStar`,
    `IsGDDTypeSBBD`, `IsSBBDStar.transpose_mul_eq_kronecker`, `ex2DesignMatrix`,
    `isGDDTypeSBBD_ex2DesignMatrix`, `ex2DesignMatrix_transpose_mul`.
  - Section 3 (Group Divisible Designs and SBBDs, Bose–Connor Property,
    $\mathrm{SBBD}^*$ and spanning GDD Properties, group-permutation Property):
    `gdd_double_count`, `gdd_param_identity`, `gdd_lam1_le_r`, `gdd_lam2_le_r`,
    `gdd_bose_connor_relations`, `isGDDTypeSBBDStar_of_isGroupDivisibleDesign`,
    `isGDDTypeSBBD_of_isGroupDivisibleDesign`, `permuteGroupMatrix`,
    `isGroupDivisibleDesign_permuteGroupMatrix`,
    `isGroupDivisibleDesign_permuteGroupMatrix_transpose_mul`, `ex3BeforeMatrix`, `ex3AfterMatrix`,
    `isGroupDivisibleDesign_ex3BeforeMatrix`, `not_isSpanningDesignMatrix_ex3BeforeMatrix`,
    `ex3AfterMatrix_eq_permuteGroupMatrix`, `isGDDTypeSBBD_ex3AfterMatrix`,
    `ex3BeforeMatrix_transpose_mul_eq_ex3AfterMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2308_16402

/-! ### Sections 1–2: Design Matrices, Spanning Conditions, and SBBDs -/

section DesignMatrix

variable {B V₁ V₂ : Type*}

/-- The $\{0, 1\}$-valued design matrix of a family of bipartite blocks
`blocks : B → Finset (V₁ × V₂)` on $K_{V_1, V_2}$. -/
noncomputable def designMatrix (blocks : B → Finset (V₁ × V₂)) : Matrix B (V₁ × V₂) ℝ :=
  Matrix.of fun k e ↦ @ite ℝ (e ∈ blocks k) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `designMatrix`. -/
lemma designMatrix_def (blocks : B → Finset (V₁ × V₂)) :
    designMatrix blocks =
      Matrix.of fun k e ↦ @ite ℝ (e ∈ blocks k) (Classical.propDecidable _) 1 0 := rfl

/-- Entrywise evaluation of `designMatrix`. -/
lemma designMatrix_apply (blocks : B → Finset (V₁ × V₂)) (k : B) (e : V₁ × V₂) :
    designMatrix blocks k e = @ite ℝ (e ∈ blocks k) (Classical.propDecidable _) 1 0 := rfl

/-- The `(k, e)`-entry of `designMatrix blocks` is `1` when `e ∈ blocks k`. -/
@[simp]
lemma designMatrix_apply_of_mem {blocks : B → Finset (V₁ × V₂)} {k : B} {e : V₁ × V₂}
    (h : e ∈ blocks k) : designMatrix blocks k e = 1 := by
  simp [designMatrix_apply, h]

/-- The `(k, e)`-entry of `designMatrix blocks` is `0` when `e ∉ blocks k`. -/
@[simp]
lemma designMatrix_apply_of_notMem {blocks : B → Finset (V₁ × V₂)} {k : B} {e : V₁ × V₂}
    (h : e ∉ blocks k) : designMatrix blocks k e = 0 := by
  simp [designMatrix_apply, h]

/-- Every `designMatrix blocks` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_designMatrix (blocks : B → Finset (V₁ × V₂)) :
    AssociationScheme.IsZeroOneMatrix (designMatrix blocks) := fun k e ↦ by
  classical
  by_cases h : e ∈ blocks k
  · exact Or.inr (designMatrix_apply_of_mem h)
  · exact Or.inl (designMatrix_apply_of_notMem h)

/-- The $B \times V_2$ submatrix $X_i$ consisting of the columns indexed by `(i, j)` for
`j : V₂`. -/
def submatrixX (X : Matrix B (V₁ × V₂) ℝ) (i : V₁) : Matrix B V₂ ℝ :=
  Matrix.of fun k j ↦ X k (i, j)

/-- Definitional unfolding of `submatrixX`. -/
lemma submatrixX_def (X : Matrix B (V₁ × V₂) ℝ) (i : V₁) :
    submatrixX X i = Matrix.of fun k j ↦ X k (i, j) := rfl

/-- Entrywise evaluation of `submatrixX`. -/
@[simp, grind =]
lemma submatrixX_apply (X : Matrix B (V₁ × V₂) ℝ) (i : V₁) (k : B) (j : V₂) :
    submatrixX X i k j = X k (i, j) := rfl

/-- Every column-group submatrix of a $\{0, 1\}$-matrix is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_submatrixX {X : Matrix B (V₁ × V₂) ℝ}
    (hX : AssociationScheme.IsZeroOneMatrix X) (i : V₁) :
    AssociationScheme.IsZeroOneMatrix (submatrixX X i) := fun k j ↦ hX k (i, j)

/-- A family of bipartite subgraphs `blocks : B → Finset (V₁ × V₂)` is *spanning* if every block
hits every vertex in `V₁` and every vertex in `V₂`. -/
def IsSpanningBipartiteBlocks (blocks : B → Finset (V₁ × V₂)) : Prop :=
  ∀ k : B, (∀ i : V₁, ∃ j : V₂, (i, j) ∈ blocks k) ∧ (∀ j : V₂, ∃ i : V₁, (i, j) ∈ blocks k)

/-- Definitional unfolding of `IsSpanningBipartiteBlocks`. -/
lemma isSpanningBipartiteBlocks_def (blocks : B → Finset (V₁ × V₂)) :
    IsSpanningBipartiteBlocks blocks =
      (∀ k : B, (∀ i : V₁, ∃ j : V₂, (i, j) ∈ blocks k) ∧
        (∀ j : V₂, ∃ i : V₁, (i, j) ∈ blocks k)) := rfl

/-- Characterization of `IsSpanningBipartiteBlocks`. -/
@[simp, grind =]
lemma isSpanningBipartiteBlocks_iff {blocks : B → Finset (V₁ × V₂)} :
    IsSpanningBipartiteBlocks blocks ↔
      ∀ k : B, (∀ i : V₁, ∃ j : V₂, (i, j) ∈ blocks k) ∧
        (∀ j : V₂, ∃ i : V₁, (i, j) ∈ blocks k) := Iff.rfl

/-- Matrix spanning condition for a design matrix `X : Matrix B (V₁ × V₂) ℝ`: every row of
`submatrixX X i` is nonzero for each `i : V₁`, and `∑ i : V₁, submatrixX X i` has no zero
entry. -/
def IsSpanningDesignMatrix [Fintype V₁] (X : Matrix B (V₁ × V₂) ℝ) : Prop :=
  (∀ i : V₁, ∀ k : B, (submatrixX X i) k ≠ 0) ∧
    ∀ k : B, ∀ j : V₂, (∑ i : V₁, submatrixX X i) k j ≠ 0

/-- Definitional unfolding of `IsSpanningDesignMatrix`. -/
lemma isSpanningDesignMatrix_def [Fintype V₁] (X : Matrix B (V₁ × V₂) ℝ) :
    IsSpanningDesignMatrix X =
      ((∀ i : V₁, ∀ k : B, (submatrixX X i) k ≠ 0) ∧
        ∀ k : B, ∀ j : V₂, (∑ i : V₁, submatrixX X i) k j ≠ 0) := rfl

/-- Characterization of `IsSpanningDesignMatrix`. -/
@[simp, grind =]
lemma isSpanningDesignMatrix_iff [Fintype V₁] {X : Matrix B (V₁ × V₂) ℝ} :
    IsSpanningDesignMatrix X ↔
      (∀ i : V₁, ∀ k : B, (submatrixX X i) k ≠ 0) ∧
        ∀ k : B, ∀ j : V₂, (∑ i : V₁, submatrixX X i) k j ≠ 0 := Iff.rfl

/-- For a $\{0, 1\}$-matrix `X`, `IsSpanningDesignMatrix X` holds iff every block row contains a
`1` in every group `i : V₁` and in every second coordinate `j : V₂`. -/
theorem isSpanningDesignMatrix_iff_of_isZeroOne [Fintype V₁] {X : Matrix B (V₁ × V₂) ℝ}
    (hX : AssociationScheme.IsZeroOneMatrix X) :
    IsSpanningDesignMatrix X ↔
      (∀ k : B, ∀ i : V₁, ∃ j : V₂, X k (i, j) = 1) ∧
        (∀ k : B, ∀ j : V₂, ∃ i : V₁, X k (i, j) = 1) := by
  have hnonneg : ∀ (k : B) (j : V₂) (i : V₁), 0 ≤ X k (i, j) := fun k j i ↦ by
    rcases hX k (i, j) with h0 | h1 <;> linarith
  refine ⟨fun ⟨hrow, hsum⟩ ↦ ⟨fun k i ↦ ?_, fun k j ↦ ?_⟩,
    fun ⟨hleft, hright⟩ ↦ ⟨fun i k h0 ↦ ?_, fun k j h0 ↦ ?_⟩⟩
  · have hne : ∃ j : V₂, (submatrixX X i) k j ≠ 0 := by
      by_contra! hall; exact hrow i k (funext hall)
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, (hX k (i, j)).resolve_left (by simpa using hj)⟩
  · have hsum_ne : ∑ i : V₁, X k (i, j) ≠ 0 := by simpa [Matrix.sum_apply] using hsum k j
    by_contra! hall
    have hall0 : ∀ i : V₁, X k (i, j) = 0 := fun i ↦ (hX k (i, j)).resolve_right (hall i)
    exact hsum_ne (Finset.sum_eq_zero fun i _ ↦ hall0 i)
  · obtain ⟨j, hj⟩ := hleft k i
    have hval := congr_fun h0 j
    simp [hj] at hval
  · obtain ⟨i₀, hi₀⟩ := hright k j
    have hge : (1 : ℝ) ≤ (∑ i : V₁, submatrixX X i) k j := by
      rw [Matrix.sum_apply]
      calc (1 : ℝ) = X k (i₀, j) := hi₀.symm
        _ ≤ ∑ i : V₁, X k (i, j) :=
          Finset.single_le_sum (fun i _ ↦ hnonneg k j i) (Finset.mem_univ i₀)
        _ = ∑ i : V₁, submatrixX X i k j := rfl
    linarith

/-- The design matrix of `blocks : B → Finset (V₁ × V₂)` satisfies the matrix spanning condition
if and only if `blocks` satisfies the combinatorial bipartite spanning condition. -/
theorem isSpanningDesignMatrix_designMatrix_iff [Fintype V₁] (blocks : B → Finset (V₁ × V₂)) :
    IsSpanningDesignMatrix (designMatrix blocks) ↔ IsSpanningBipartiteBlocks blocks := by
  rw [isSpanningDesignMatrix_iff_of_isZeroOne (isZeroOneMatrix_designMatrix blocks),
    isSpanningBipartiteBlocks_iff]
  have heq : ∀ k i j, designMatrix blocks k (i, j) = 1 ↔ (i, j) ∈ blocks k := fun k i j ↦ by
    classical
    by_cases h : (i, j) ∈ blocks k
    · simp [h]
    · simp [h]
  simp only [heq]
  exact ⟨fun ⟨h₁, h₂⟩ k ↦ ⟨h₁ k, h₂ k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩

end DesignMatrix

section SBBDDefinitions

variable {B V₁ V₂ : Type*}

/-- A $\{0, 1\}$-matrix `X : Matrix B (V₁ × V₂) ℝ` defines an $\mathrm{SBBD}^*$ with parameters
$(\mu, \lambda_{12}, \lambda_{21}, \lambda_{22})$ if its submatrices $X_i$ satisfy the
concurrence conditions $\mathrm{diag}(X_i^\top X_i) = \mu$, off-diagonal entries of
$X_i^\top X_i$ equal $\lambda_{12}$, $\mathrm{diag}(X_i^\top X_{i'}) = \lambda_{21}$ for
$i \ne i'$, and off-diagonal entries of $X_i^\top X_{i'}$ equal $\lambda_{22}$ for $i \ne i'$. -/
def IsSBBDStar [Fintype B] (X : Matrix B (V₁ × V₂) ℝ) (mu lam12 lam21 lam22 : ℕ) : Prop :=
  AssociationScheme.IsZeroOneMatrix X ∧
    (∀ i : V₁, ∀ j : V₂, ((submatrixX X i)ᵀ * submatrixX X i) j j = mu) ∧
    (∀ i : V₁, ∀ j j' : V₂, j ≠ j' → ((submatrixX X i)ᵀ * submatrixX X i) j j' = lam12) ∧
    (∀ i i' : V₁, i ≠ i' → ∀ j : V₂, ((submatrixX X i)ᵀ * submatrixX X i') j j = lam21) ∧
    (∀ i i' : V₁, i ≠ i' → ∀ j j' : V₂, j ≠ j' →
      ((submatrixX X i)ᵀ * submatrixX X i') j j' = lam22)

/-- Definitional unfolding of `IsSBBDStar`. -/
lemma isSBBDStar_def [Fintype B] (X : Matrix B (V₁ × V₂) ℝ) (mu lam12 lam21 lam22 : ℕ) :
    IsSBBDStar X mu lam12 lam21 lam22 =
      (AssociationScheme.IsZeroOneMatrix X ∧
        (∀ i : V₁, ∀ j : V₂, ((submatrixX X i)ᵀ * submatrixX X i) j j = mu) ∧
        (∀ i : V₁, ∀ j j' : V₂, j ≠ j' → ((submatrixX X i)ᵀ * submatrixX X i) j j' = lam12) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j : V₂, ((submatrixX X i)ᵀ * submatrixX X i') j j = lam21) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j j' : V₂, j ≠ j' →
          ((submatrixX X i)ᵀ * submatrixX X i') j j' = lam22)) := rfl

/-- Characterization of `IsSBBDStar`. -/
@[simp, grind =]
lemma isSBBDStar_iff [Fintype B] {X : Matrix B (V₁ × V₂) ℝ} {mu lam12 lam21 lam22 : ℕ} :
    IsSBBDStar X mu lam12 lam21 lam22 ↔
      AssociationScheme.IsZeroOneMatrix X ∧
        (∀ i : V₁, ∀ j : V₂, ((submatrixX X i)ᵀ * submatrixX X i) j j = mu) ∧
        (∀ i : V₁, ∀ j j' : V₂, j ≠ j' → ((submatrixX X i)ᵀ * submatrixX X i) j j' = lam12) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j : V₂, ((submatrixX X i)ᵀ * submatrixX X i') j j = lam21) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j j' : V₂, j ≠ j' →
          ((submatrixX X i)ᵀ * submatrixX X i') j j' = lam22) := Iff.rfl

/-- An $\mathrm{SBBD}$ is an $\mathrm{SBBD}^*$ satisfying the spanning condition
`IsSpanningDesignMatrix`. -/
def IsSBBD [Fintype B] [Fintype V₁] (X : Matrix B (V₁ × V₂) ℝ)
    (mu lam12 lam21 lam22 : ℕ) : Prop :=
  IsSBBDStar X mu lam12 lam21 lam22 ∧ IsSpanningDesignMatrix X

/-- Definitional unfolding of `IsSBBD`. -/
lemma isSBBD_def [Fintype B] [Fintype V₁] (X : Matrix B (V₁ × V₂) ℝ)
    (mu lam12 lam21 lam22 : ℕ) :
    IsSBBD X mu lam12 lam21 lam22 =
      (IsSBBDStar X mu lam12 lam21 lam22 ∧ IsSpanningDesignMatrix X) := rfl

/-- Characterization of `IsSBBD`. -/
@[simp, grind =]
lemma isSBBD_iff [Fintype B] [Fintype V₁] {X : Matrix B (V₁ × V₂) ℝ}
    {mu lam12 lam21 lam22 : ℕ} :
    IsSBBD X mu lam12 lam21 lam22 ↔
      IsSBBDStar X mu lam12 lam21 lam22 ∧ IsSpanningDesignMatrix X := Iff.rfl

/-- A GDD-type $\mathrm{SBBD}^*$ is an $\mathrm{SBBD}^*$ with $\lambda_{21} = \lambda_{22}$. -/
def IsGDDTypeSBBDStar [Fintype B] (X : Matrix B (V₁ × V₂) ℝ)
    (mu lam12 lam21 lam22 : ℕ) : Prop :=
  IsSBBDStar X mu lam12 lam21 lam22 ∧ lam21 = lam22

/-- Definitional unfolding of `IsGDDTypeSBBDStar`. -/
lemma isGDDTypeSBBDStar_def [Fintype B] (X : Matrix B (V₁ × V₂) ℝ)
    (mu lam12 lam21 lam22 : ℕ) :
    IsGDDTypeSBBDStar X mu lam12 lam21 lam22 =
      (IsSBBDStar X mu lam12 lam21 lam22 ∧ lam21 = lam22) := rfl

/-- Characterization of `IsGDDTypeSBBDStar`. -/
@[simp, grind =]
lemma isGDDTypeSBBDStar_iff [Fintype B] {X : Matrix B (V₁ × V₂) ℝ}
    {mu lam12 lam21 lam22 : ℕ} :
    IsGDDTypeSBBDStar X mu lam12 lam21 lam22 ↔
      IsSBBDStar X mu lam12 lam21 lam22 ∧ lam21 = lam22 := Iff.rfl

/-- A GDD-type $\mathrm{SBBD}$ is an $\mathrm{SBBD}$ with $\lambda_{21} = \lambda_{22}$. -/
def IsGDDTypeSBBD [Fintype B] [Fintype V₁] (X : Matrix B (V₁ × V₂) ℝ)
    (mu lam12 lam21 lam22 : ℕ) : Prop :=
  IsSBBD X mu lam12 lam21 lam22 ∧ lam21 = lam22

/-- Definitional unfolding of `IsGDDTypeSBBD`. -/
lemma isGDDTypeSBBD_def [Fintype B] [Fintype V₁] (X : Matrix B (V₁ × V₂) ℝ)
    (mu lam12 lam21 lam22 : ℕ) :
    IsGDDTypeSBBD X mu lam12 lam21 lam22 =
      (IsSBBD X mu lam12 lam21 lam22 ∧ lam21 = lam22) := rfl

/-- Characterization of `IsGDDTypeSBBD`. -/
@[simp, grind =]
lemma isGDDTypeSBBD_iff [Fintype B] [Fintype V₁] {X : Matrix B (V₁ × V₂) ℝ}
    {mu lam12 lam21 lam22 : ℕ} :
    IsGDDTypeSBBD X mu lam12 lam21 lam22 ↔
      IsSBBD X mu lam12 lam21 lam22 ∧ lam21 = lam22 := Iff.rfl

/-- Combinatorial subgraph-family formulation of a spanning bipartite block design on
$K_{V_1, V_2}$: every block spans $V_1$ and $V_2$, every edge occurs $\mu$ times, and edge pairs
of types $(i, j)/(i, j')$, $(i, j)/(i', j)$, and $(i, j)/(i', j')$ occur $\lambda_{12}$,
$\lambda_{21}$, and $\lambda_{22}$ times respectively. -/
def IsCombinatorialSBBD [Fintype B] (blocks : B → Finset (V₁ × V₂))
    (mu lam12 lam21 lam22 : ℕ) : Prop :=
  IsSpanningBipartiteBlocks blocks ∧
    (∀ i : V₁, ∀ j : V₂,
      (by classical exact (Finset.univ.filter fun k : B ↦ (i, j) ∈ blocks k).card) = mu) ∧
    (∀ i : V₁, ∀ j j' : V₂, j ≠ j' →
      (by classical exact
        (Finset.univ.filter fun k : B ↦
          (i, j) ∈ blocks k ∧ (i, j') ∈ blocks k).card) = lam12) ∧
    (∀ i i' : V₁, i ≠ i' → ∀ j : V₂,
      (by classical exact
        (Finset.univ.filter fun k : B ↦
          (i, j) ∈ blocks k ∧ (i', j) ∈ blocks k).card) = lam21) ∧
    (∀ i i' : V₁, i ≠ i' → ∀ j j' : V₂, j ≠ j' →
      (by classical exact
        (Finset.univ.filter fun k : B ↦
          (i, j) ∈ blocks k ∧ (i', j') ∈ blocks k).card) = lam22)

/-- Definitional unfolding of `IsCombinatorialSBBD`. -/
lemma isCombinatorialSBBD_def [Fintype B] (blocks : B → Finset (V₁ × V₂))
    (mu lam12 lam21 lam22 : ℕ) :
    IsCombinatorialSBBD blocks mu lam12 lam21 lam22 =
      (IsSpanningBipartiteBlocks blocks ∧
        (∀ i : V₁, ∀ j : V₂,
          (by classical exact (Finset.univ.filter fun k : B ↦ (i, j) ∈ blocks k).card) = mu) ∧
        (∀ i : V₁, ∀ j j' : V₂, j ≠ j' →
          (by classical exact
            (Finset.univ.filter fun k : B ↦
              (i, j) ∈ blocks k ∧ (i, j') ∈ blocks k).card) = lam12) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j : V₂,
          (by classical exact
            (Finset.univ.filter fun k : B ↦
              (i, j) ∈ blocks k ∧ (i', j) ∈ blocks k).card) = lam21) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j j' : V₂, j ≠ j' →
          (by classical exact
            (Finset.univ.filter fun k : B ↦
              (i, j) ∈ blocks k ∧ (i', j') ∈ blocks k).card) = lam22)) := rfl

/-- Characterization of `IsCombinatorialSBBD` when `V₁` and `V₂` have decidable equality. -/
@[simp, grind =]
lemma isCombinatorialSBBD_iff [Fintype B] [DecidableEq V₁] [DecidableEq V₂]
    {blocks : B → Finset (V₁ × V₂)} {mu lam12 lam21 lam22 : ℕ} :
    IsCombinatorialSBBD blocks mu lam12 lam21 lam22 ↔
      IsSpanningBipartiteBlocks blocks ∧
        (∀ i : V₁, ∀ j : V₂, (Finset.univ.filter fun k : B ↦ (i, j) ∈ blocks k).card = mu) ∧
        (∀ i : V₁, ∀ j j' : V₂, j ≠ j' →
          (Finset.univ.filter fun k : B ↦ (i, j) ∈ blocks k ∧ (i, j') ∈ blocks k).card = lam12) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j : V₂,
          (Finset.univ.filter fun k : B ↦ (i, j) ∈ blocks k ∧ (i', j) ∈ blocks k).card = lam21) ∧
        (∀ i i' : V₁, i ≠ i' → ∀ j j' : V₂, j ≠ j' →
          (Finset.univ.filter fun k : B ↦
            (i, j) ∈ blocks k ∧ (i', j') ∈ blocks k).card = lam22) := by
  rw [isCombinatorialSBBD_def]; congr!

private lemma submatrixX_designMatrix_mul_apply [Fintype B] (blocks : B → Finset (V₁ × V₂))
    (i i' : V₁) (j j' : V₂) :
    ((submatrixX (designMatrix blocks) i)ᵀ * submatrixX (designMatrix blocks) i') j j' =
      (by classical exact
        ((Finset.univ.filter fun k : B ↦
          (i, j) ∈ blocks k ∧ (i', j') ∈ blocks k).card : ℝ)) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ k : B,
      (submatrixX (designMatrix blocks) i)ᵀ j k * submatrixX (designMatrix blocks) i' k j' =
        if (i, j) ∈ blocks k ∧ (i', j') ∈ blocks k then (1 : ℝ) else 0 := fun k ↦ by
    by_cases h₁ : (i, j) ∈ blocks k <;> by_cases h₂ : (i', j') ∈ blocks k <;>
      simp [h₁, h₂]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The design matrix of a block family `blocks : B → Finset (V₁ × V₂)` satisfies `IsSBBD` if and
only if `blocks` satisfies the five combinatorial SBBD conditions `IsCombinatorialSBBD`. -/
theorem isSBBD_designMatrix_iff [Fintype B] [Fintype V₁] (blocks : B → Finset (V₁ × V₂))
    (mu lam12 lam21 lam22 : ℕ) :
    IsSBBD (designMatrix blocks) mu lam12 lam21 lam22 ↔
      IsCombinatorialSBBD blocks mu lam12 lam21 lam22 := by
  classical
  rw [isSBBD_iff, and_comm, isSBBDStar_iff, isSpanningDesignMatrix_designMatrix_iff,
    isCombinatorialSBBD_def]
  have hcard : ∀ (i i' : V₁) (j j' : V₂) (n : ℕ),
      ((submatrixX (designMatrix blocks) i)ᵀ * submatrixX (designMatrix blocks) i') j j' = n ↔
        (by classical exact
          (Finset.univ.filter fun k : B ↦ (i, j) ∈ blocks k ∧ (i', j') ∈ blocks k).card) = n :=
    fun i i' j j' n ↦ by
      rw [submatrixX_designMatrix_mul_apply, Nat.cast_inj]
  have hdiag : ∀ (i : V₁) (j : V₂) (n : ℕ),
      ((submatrixX (designMatrix blocks) i)ᵀ * submatrixX (designMatrix blocks) i) j j = n ↔
        (by classical exact (Finset.univ.filter fun k : B ↦ (i, j) ∈ blocks k).card) = n :=
    fun i j n ↦ by
      rw [hcard]
      simp only [and_self]
  simp only [isZeroOneMatrix_designMatrix, true_and, hdiag, hcard]

/-- Kronecker-product decomposition of the information matrix $X^\top X$ of an $\mathrm{SBBD}^*$
with parameters $(\mu, \lambda_{12}, \lambda_{21}, \lambda_{22})$. -/
theorem IsSBBDStar.transpose_mul_eq_kronecker [Fintype B] [DecidableEq V₁] [DecidableEq V₂]
    {X : Matrix B (V₁ × V₂) ℝ} {mu lam12 lam21 lam22 : ℕ}
    (h : IsSBBDStar X mu lam12 lam21 lam22) :
    Xᵀ * X =
      (1 : Matrix V₁ V₁ ℝ) ⊗ₖ
          (((mu : ℝ) - lam12) • 1 + (lam12 : ℝ) • AssociationScheme.allOnes V₂ ℝ) +
        (AssociationScheme.allOnes V₁ ℝ - 1) ⊗ₖ
          (((lam21 : ℝ) - lam22) • 1 + (lam22 : ℝ) • AssociationScheme.allOnes V₂ ℝ) := by
  rcases h with ⟨_, hmu, h12, h21, h22⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hsub : (Xᵀ * X) (i, j) (i', j') = ((submatrixX X i)ᵀ * submatrixX X i') j j' := by
    simp [Matrix.mul_apply]
  rw [hsub]
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj; simpa using hmu i j
    · simpa [hj] using h12 i j j' hj
  · by_cases hj : j = j'
    · subst hj; simpa [hi] using h21 i i' hi j
    · simpa [hi, hj] using h22 i i' hi j j' hj

/-- Kronecker-product decomposition of the information matrix $X^\top X$ of a GDD-type
$\mathrm{SBBD}^*$, where $\lambda_{21} = \lambda_{22}$. -/
theorem IsGDDTypeSBBDStar.transpose_mul_eq_kronecker [Fintype B] [DecidableEq V₁] [DecidableEq V₂]
    {X : Matrix B (V₁ × V₂) ℝ} {mu lam12 lam21 lam22 : ℕ}
    (h : IsGDDTypeSBBDStar X mu lam12 lam21 lam22) :
    Xᵀ * X =
      (1 : Matrix V₁ V₁ ℝ) ⊗ₖ
          (((mu : ℝ) - lam12) • 1 + (lam12 : ℝ) • AssociationScheme.allOnes V₂ ℝ) +
        (AssociationScheme.allOnes V₁ ℝ - 1) ⊗ₖ
          ((lam22 : ℝ) • AssociationScheme.allOnes V₂ ℝ) := by
  rw [h.1.transpose_mul_eq_kronecker, h.2, sub_self, zero_smul, zero_add]

end SBBDDefinitions

/-! ### Section 3: Group Divisible Designs, Bose–Connor Relations, and Group Permutations -/

section GroupDivisibleAndSBBD

section BoseConnorRelations

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]
variable {g : X → ι} {B : Matrix X b ℝ} {r k lam1 lam2 m g' : ℕ}

/-- Double counting for a group divisible design: $k \cdot |b| = (m g') \cdot r$. -/
theorem gdd_double_count (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m g') :
    k * Fintype.card b = m * g' * r := by
  simpa [mul_comm] using h.double_count_mul.symm

/-- Bose–Connor concurrence-parameter identity for a group divisible design with $m \ge 1$ and
$k \ge 1$: $(g' - 1) \lambda_1 + g' (m - 1) \lambda_2 = r (k - 1)$. -/
theorem gdd_param_identity (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m g')
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (g' - 1) * lam1 + g' * (m - 1) * lam2 = r * (k - 1) :=
  (h.param_identity_sub hm hk).symm

/-- First Bose–Connor inequality for a group divisible design with $m \ge 1$: $\lambda_1 \le r$. -/
theorem gdd_lam1_le_r (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m g')
    (hm : 1 ≤ m) : lam1 ≤ r :=
  h.lam₁_le_r hm

/-- Second Bose–Connor bound for a group divisible design with $m \ge 2$: $\lambda_2 \le r$. -/
theorem gdd_lam2_le_r (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m g')
    (hm : 2 ≤ m) : lam2 ≤ r := by
  have hι : 1 < Fintype.card ι := by rw [h.card_groups]; exact hm
  obtain ⟨i₁, i₂, hi⟩ := Fintype.one_lt_card_iff.mp hι
  have hpos₁ : 0 < (Finset.univ.filter fun x : X ↦ g x = i₁).card := by
    rw [h.card_fiber i₁]; have := h.two_le_n; omega
  have hpos₂ : 0 < (Finset.univ.filter fun x : X ↦ g x = i₂).card := by
    rw [h.card_fiber i₂]; have := h.two_le_n; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos₁
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos₂
  have hgx : g x = i₁ := (Finset.mem_filter.mp hx).2
  have hgy : g y = i₂ := (Finset.mem_filter.mp hy).2
  have hne : g x ≠ g y := by rw [hgx, hgy]; exact hi
  have hle : (lam2 : ℝ) ≤ (r : ℝ) := by
    rw [← h.diff_group_pair x y hne, ← h.row_sum x, Matrix.mul_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.transpose_apply]
    rcases h.isZeroOne x j with h0 | h1 <;> rcases h.isZeroOne y j with h0' | h1' <;> simp [*]
  exact Nat.cast_le.mp hle

/-- Combined Bose–Connor parameter relations for a group divisible design with $m \ge 2$ and
$k \ge 1$: $k N = v r$, $(g' - 1) \lambda_1 + g' (m - 1) \lambda_2 = r (k - 1)$, $\lambda_1 \le r$,
and $\lambda_2 \le r$. -/
theorem gdd_bose_connor_relations (h : BlockDesign.IsGroupDivisibleDesign g B r k lam1 lam2 m g')
    (hm : 2 ≤ m) (hk : 1 ≤ k) :
    k * Fintype.card b = m * g' * r ∧
      (g' - 1) * lam1 + g' * (m - 1) * lam2 = r * (k - 1) ∧
      lam1 ≤ r ∧ lam2 ≤ r :=
  ⟨gdd_double_count h, gdd_param_identity h (by omega) hk,
    gdd_lam1_le_r h (by omega), gdd_lam2_le_r h hm⟩

end BoseConnorRelations

section GDDToSBBD

variable {B V₁ V₂ : Type*} [Fintype B]

/-- Any $\{0, 1\}$-matrix `X : Matrix B (V₁ × V₂) ℝ` whose point-by-block transpose has constant
row sum `r`, constant within-group pair concurrence `lam1`, and constant between-group pair
concurrence `lam2` gives a GDD-type $\mathrm{SBBD}^*$ with parameters `(r, lam1, lam2, lam2)`
(covering variable block sizes as well as uniform block size). -/
theorem isGDDTypeSBBDStar_of_group_concurrence {X : Matrix B (V₁ × V₂) ℝ} {r lam1 lam2 : ℕ}
    (hzo : AssociationScheme.IsZeroOneMatrix X)
    (hrow : ∀ e : V₁ × V₂, ∑ k : B, Xᵀ e k = r)
    (hsame : ∀ e₁ e₂ : V₁ × V₂, e₁ ≠ e₂ → e₁.1 = e₂.1 → (Xᵀ * X) e₁ e₂ = lam1)
    (hdiff : ∀ e₁ e₂ : V₁ × V₂, e₁.1 ≠ e₂.1 → (Xᵀ * X) e₁ e₂ = lam2) :
    IsGDDTypeSBBDStar X r lam1 lam2 lam2 := by
  refine ⟨⟨hzo, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i j
    have hmul : ((submatrixX X i)ᵀ * submatrixX X i) j j = (Xᵀ * X) (i, j) (i, j) := by
      simp [Matrix.mul_apply]
    rw [hmul, Matrix.mul_apply]
    calc ∑ k : B, Xᵀ (i, j) k * X k (i, j)
        = ∑ k : B, X k (i, j) * X k (i, j) := rfl
      _ = ∑ k : B, X k (i, j) := Finset.sum_congr rfl fun k _ ↦ hzo.mul_self_entry k (i, j)
      _ = ∑ k : B, Xᵀ (i, j) k := rfl
      _ = r := hrow (i, j)
  · intro i j j' hjj'
    have hmul : ((submatrixX X i)ᵀ * submatrixX X i) j j' = (Xᵀ * X) (i, j) (i, j') := by
      simp [Matrix.mul_apply]
    rw [hmul]
    exact hsame (i, j) (i, j') (by simp [hjj']) rfl
  · intro i i' hii' j
    have hmul : ((submatrixX X i)ᵀ * submatrixX X i') j j = (Xᵀ * X) (i, j) (i', j) := by
      simp [Matrix.mul_apply]
    rw [hmul]
    exact hdiff (i, j) (i', j) hii'
  · intro i i' hii' j j' _
    have hmul : ((submatrixX X i)ᵀ * submatrixX X i') j j' = (Xᵀ * X) (i, j) (i', j') := by
      simp [Matrix.mul_apply]
    rw [hmul]
    exact hdiff (i, j) (i', j') hii'

/-- Every group divisible design on `V₁ × V₂` with groups indexed by `Prod.fst` yields a
GDD-type $\mathrm{SBBD}^*$ with $(\mu, \lambda_{12}, \lambda_{21}, \lambda_{22}) =
(r, \lambda_1, \lambda_2, \lambda_2)$. -/
theorem isGDDTypeSBBDStar_of_isGroupDivisibleDesign [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {X : Matrix B (V₁ × V₂) ℝ} {r k lam1 lam2 v₁ v₂ : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign (Prod.fst : V₁ × V₂ → V₁) Xᵀ r k lam1 lam2 v₁ v₂) :
    IsGDDTypeSBBDStar X r lam1 lam2 lam2 :=
  isGDDTypeSBBDStar_of_group_concurrence (fun b e ↦ h.isZeroOne e b) h.row_sum
    (fun e₁ e₂ hne hfst ↦ by simpa using h.same_group_pair e₁ e₂ hne hfst)
    (fun e₁ e₂ hfst ↦ by simpa using h.diff_group_pair e₁ e₂ hfst)

/-- If a group divisible design on `V₁ × V₂` meets every group `i : V₁` and every second
coordinate `j : V₂` in every block, then it forms a GDD-type $\mathrm{SBBD}$ with parameters
`(r, lam1, lam2, lam2)`. -/
theorem isGDDTypeSBBD_of_isGroupDivisibleDesign [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {X : Matrix B (V₁ × V₂) ℝ} {r k lam1 lam2 v₁ v₂ : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign (Prod.fst : V₁ × V₂ → V₁) Xᵀ r k lam1 lam2 v₁ v₂)
    (hgrp : ∀ k' : B, ∀ i : V₁, ∃ j : V₂, X k' (i, j) = 1)
    (hcoord : ∀ k' : B, ∀ j : V₂, ∃ i : V₁, X k' (i, j) = 1) :
    IsGDDTypeSBBD X r lam1 lam2 lam2 :=
  ⟨⟨isGDDTypeSBBDStar_of_isGroupDivisibleDesign h |>.1,
    (isSpanningDesignMatrix_iff_of_isZeroOne fun b e ↦ h.isZeroOne e b).mpr ⟨hgrp, hcoord⟩⟩,
    rfl⟩

end GDDToSBBD

section GroupPermutation

variable {B V₁ V₂ : Type*} [DecidableEq V₁]

/-- Rearrange the points of group `i₀ : V₁` in a design matrix `X : Matrix B (V₁ × V₂) ℝ` by a
permutation `δ : Equiv.Perm V₂` sending `(i₀, j)` to `(i₀, δ j)`. -/
def permuteGroupMatrix (X : Matrix B (V₁ × V₂) ℝ) (i₀ : V₁) (δ : Equiv.Perm V₂) :
    Matrix B (V₁ × V₂) ℝ :=
  Matrix.of fun k e ↦ if e.1 = i₀ then X k (i₀, δ.symm e.2) else X k e

/-- Definitional unfolding of `permuteGroupMatrix`. -/
lemma permuteGroupMatrix_def (X : Matrix B (V₁ × V₂) ℝ) (i₀ : V₁) (δ : Equiv.Perm V₂) :
    permuteGroupMatrix X i₀ δ =
      Matrix.of fun k e ↦ if e.1 = i₀ then X k (i₀, δ.symm e.2) else X k e := rfl

/-- Entrywise evaluation of `permuteGroupMatrix`. -/
@[simp, grind =]
lemma permuteGroupMatrix_apply (X : Matrix B (V₁ × V₂) ℝ) (i₀ : V₁) (δ : Equiv.Perm V₂)
    (k : B) (e : V₁ × V₂) :
    permuteGroupMatrix X i₀ δ k e = if e.1 = i₀ then X k (i₀, δ.symm e.2) else X k e := rfl

/-- `permuteGroupMatrix` preserves the $\{0, 1\}$-matrix property. -/
lemma isZeroOneMatrix_permuteGroupMatrix {X : Matrix B (V₁ × V₂) ℝ}
    (hX : AssociationScheme.IsZeroOneMatrix X) (i₀ : V₁) (δ : Equiv.Perm V₂) :
    AssociationScheme.IsZeroOneMatrix (permuteGroupMatrix X i₀ δ) := fun k e ↦ by
  by_cases h : e.1 = i₀ <;> simp [h, hX k]

private def groupCoordEquiv (i₀ : V₁) (δ : Equiv.Perm V₂) : Equiv.Perm (V₁ × V₂) where
  toFun e := if e.1 = i₀ then (i₀, δ e.2) else e
  invFun e := if e.1 = i₀ then (i₀, δ.symm e.2) else e
  left_inv e := by
    by_cases h : e.1 = i₀
    · simp [h, Prod.ext_iff]
    · simp [h]
  right_inv e := by
    by_cases h : e.1 = i₀
    · simp [h, Prod.ext_iff]
    · simp [h]

private lemma groupCoordEquiv_symm_fst (i₀ : V₁) (δ : Equiv.Perm V₂) (e : V₁ × V₂) :
    ((groupCoordEquiv i₀ δ).symm e).1 = e.1 := by
  by_cases h : e.1 = i₀ <;> simp [groupCoordEquiv, h]

private lemma permuteGroupMatrix_eq_apply_symm (X : Matrix B (V₁ × V₂) ℝ) (i₀ : V₁)
    (δ : Equiv.Perm V₂) (k : B) (e : V₁ × V₂) :
    permuteGroupMatrix X i₀ δ k e = X k ((groupCoordEquiv i₀ δ).symm e) := by
  by_cases h : e.1 = i₀ <;> simp [groupCoordEquiv, h]

/-- Rearranging the points within one group `i₀` by a permutation `δ : Equiv.Perm V₂` preserves
group divisibility with the exact same parameters `(r, k, lam1, lam2, v₁, v₂)`. -/
theorem isGroupDivisibleDesign_permuteGroupMatrix [Fintype B] [Fintype V₁] [Fintype V₂]
    {X : Matrix B (V₁ × V₂) ℝ} {r k lam1 lam2 v₁ v₂ : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign (Prod.fst : V₁ × V₂ → V₁) Xᵀ r k lam1 lam2 v₁ v₂)
    (i₀ : V₁) (δ : Equiv.Perm V₂) :
    BlockDesign.IsGroupDivisibleDesign (Prod.fst : V₁ × V₂ → V₁)
      (permuteGroupMatrix X i₀ δ)ᵀ r k lam1 lam2 v₁ v₂ := by
  let σ := groupCoordEquiv i₀ δ
  refine
    { isZeroOne := fun e b ↦ isZeroOneMatrix_permuteGroupMatrix (fun b e ↦ h.isZeroOne e b) i₀ δ b e
      card_groups := h.card_groups
      two_le_n := h.two_le_n
      card_fiber := h.card_fiber
      row_sum := fun e ↦ by
        simp only [Matrix.transpose_apply, permuteGroupMatrix_eq_apply_symm]
        exact h.row_sum (σ.symm e)
      col_sum := fun b ↦ by
        simp only [Matrix.transpose_apply, permuteGroupMatrix_eq_apply_symm]
        rw [Equiv.sum_comp σ.symm (fun e ↦ X b e)]
        exact h.col_sum b
      same_group_pair := fun e₁ e₂ hne hfst ↦ by
        have hmul : ((permuteGroupMatrix X i₀ δ)ᵀ * ((permuteGroupMatrix X i₀ δ)ᵀ)ᵀ) e₁ e₂ =
            (Xᵀ * Xᵀᵀ) (σ.symm e₁) (σ.symm e₂) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.transpose_transpose,
            permuteGroupMatrix_eq_apply_symm, σ]
        rw [hmul]
        exact h.same_group_pair (σ.symm e₁) (σ.symm e₂) (σ.symm.injective.ne hne)
          (by rw [groupCoordEquiv_symm_fst, groupCoordEquiv_symm_fst, hfst])
      diff_group_pair := fun e₁ e₂ hfst ↦ by
        have hmul : ((permuteGroupMatrix X i₀ δ)ᵀ * ((permuteGroupMatrix X i₀ δ)ᵀ)ᵀ) e₁ e₂ =
            (Xᵀ * Xᵀᵀ) (σ.symm e₁) (σ.symm e₂) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.transpose_transpose,
            permuteGroupMatrix_eq_apply_symm, σ]
        rw [hmul]
        exact h.diff_group_pair (σ.symm e₁) (σ.symm e₂)
          (by rw [groupCoordEquiv_symm_fst, groupCoordEquiv_symm_fst]; exact hfst) }

/-- A within-group permutation preserves `IsGDDTypeSBBDStar` with the exact same parameters and
leaves the information matrix $X^\top X$ unchanged (since $\lambda_{21} = \lambda_{22}$). -/
theorem IsGDDTypeSBBDStar.permuteGroupMatrix_transpose_mul [Fintype B]
    {X : Matrix B (V₁ × V₂) ℝ} {mu lam12 lam2 : ℕ}
    (h : IsGDDTypeSBBDStar X mu lam12 lam2 lam2) (i₀ : V₁) (δ : Equiv.Perm V₂) :
    (permuteGroupMatrix X i₀ δ)ᵀ * permuteGroupMatrix X i₀ δ = Xᵀ * X := by
  let σ := groupCoordEquiv i₀ δ
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hmul : ((permuteGroupMatrix X i₀ δ)ᵀ * permuteGroupMatrix X i₀ δ) (i, j) (i', j') =
      (Xᵀ * X) (σ.symm (i, j)) (σ.symm (i', j')) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permuteGroupMatrix_eq_apply_symm, σ]
  have hsub : ∀ a b : V₁ × V₂, (Xᵀ * X) a b = ((submatrixX X a.1)ᵀ * submatrixX X b.1) a.2 b.2 :=
    fun a b ↦ by simp [Matrix.mul_apply]
  rw [hmul, hsub, hsub]
  dsimp only [σ]
  rw [groupCoordEquiv_symm_fst, groupCoordEquiv_symm_fst]
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj; rw [h.1.2.1 i _, h.1.2.1 i j]
    · have hne : ((groupCoordEquiv i₀ δ).symm (i, j)).2 ≠
          ((groupCoordEquiv i₀ δ).symm (i, j')).2 := fun heq ↦ by
        apply hj
        have hpair : (groupCoordEquiv i₀ δ).symm (i, j) = (groupCoordEquiv i₀ δ).symm (i, j') :=
          Prod.ext (by rw [groupCoordEquiv_symm_fst, groupCoordEquiv_symm_fst]) heq
        exact congrArg Prod.snd ((groupCoordEquiv i₀ δ).symm.injective hpair)
      rw [h.1.2.2.1 i _ _ hne, h.1.2.2.1 i j j' hj]
  · by_cases hj : j = j'
    · subst hj
      by_cases hj' : ((groupCoordEquiv i₀ δ).symm (i, j)).2 =
          ((groupCoordEquiv i₀ δ).symm (i', j)).2
      · rw [hj', h.1.2.2.2.1 i i' hi _, h.1.2.2.2.1 i i' hi j]
      · rw [h.1.2.2.2.2 i i' hi _ _ hj', ← h.2, h.1.2.2.2.1 i i' hi j]
    · by_cases hj' : ((groupCoordEquiv i₀ δ).symm (i, j)).2 =
          ((groupCoordEquiv i₀ δ).symm (i', j')).2
      · rw [hj', h.1.2.2.2.1 i i' hi _, h.2, h.1.2.2.2.2 i i' hi j j' hj]
      · rw [h.1.2.2.2.2 i i' hi _ _ hj', h.1.2.2.2.2 i i' hi j j' hj]

/-- A within-group permutation preserves `IsGDDTypeSBBDStar` with the exact same parameters. -/
theorem IsGDDTypeSBBDStar.permuteGroupMatrix [Fintype B]
    {X : Matrix B (V₁ × V₂) ℝ} {mu lam12 lam2 : ℕ}
    (h : IsGDDTypeSBBDStar X mu lam12 lam2 lam2) (i₀ : V₁) (δ : Equiv.Perm V₂) :
    IsGDDTypeSBBDStar (permuteGroupMatrix X i₀ δ) mu lam12 lam2 lam2 := by
  have heq := h.permuteGroupMatrix_transpose_mul i₀ δ
  have hsub : ∀ (Y : Matrix B (V₁ × V₂) ℝ) (i i' : V₁) (j j' : V₂),
      ((submatrixX Y i)ᵀ * submatrixX Y i') j j' = (Yᵀ * Y) (i, j) (i', j') := fun Y i i' j j' ↦ by
    simp [Matrix.mul_apply]
  refine ⟨⟨isZeroOneMatrix_permuteGroupMatrix h.1.1 i₀ δ,
    fun i j ↦ ?_, fun i j j' hjj' ↦ ?_, fun i i' hii' j ↦ ?_, fun i i' hii' j j' hjj' ↦ ?_⟩, rfl⟩
  · simpa [hsub, heq] using h.1.2.1 i j
  · simpa [hsub, heq] using h.1.2.2.1 i j j' hjj'
  · simpa [hsub, heq] using h.1.2.2.2.1 i i' hii' j
  · simpa [hsub, heq] using h.1.2.2.2.2 i i' hii' j j' hjj'

/-- A within-group permutation of a GDD design matrix leaves $X^\top X$ unchanged. -/
theorem isGroupDivisibleDesign_permuteGroupMatrix_transpose_mul [Fintype B] [Fintype V₁]
    [Fintype V₂] {X : Matrix B (V₁ × V₂) ℝ} {r k lam1 lam2 v₁ v₂ : ℕ}
    (h : BlockDesign.IsGroupDivisibleDesign (Prod.fst : V₁ × V₂ → V₁) Xᵀ r k lam1 lam2 v₁ v₂)
    (i₀ : V₁) (δ : Equiv.Perm V₂) :
    (permuteGroupMatrix X i₀ δ)ᵀ * permuteGroupMatrix X i₀ δ = Xᵀ * X :=
  (isGDDTypeSBBDStar_of_isGroupDivisibleDesign h).permuteGroupMatrix_transpose_mul i₀ δ

end GroupPermutation

end GroupDivisibleAndSBBD

/-! ### Explicit $9 \times 9$ Realizations -/

section ConcreteExamples

/-- Row-indicator lookup table on `Fin 3 × Fin 3` from nine `{0, 1}` entries. -/
def row33 (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℕ) : Fin 3 × Fin 3 → Bool
  | (0, 0) => a₀ == 1 | (0, 1) => a₁ == 1 | (0, 2) => a₂ == 1
  | (1, 0) => b₀ == 1 | (1, 1) => b₁ == 1 | (1, 2) => b₂ == 1
  | (2, 0) => c₀ == 1 | (2, 1) => c₁ == 1 | (2, 2) => c₂ == 1

/-- Definitional unfolding of `row33`. -/
lemma row33_def (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℕ) :
    row33 a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ = fun e : Fin 3 × Fin 3 ↦ match e with
      | (0, 0) => a₀ == 1 | (0, 1) => a₁ == 1 | (0, 2) => a₂ == 1
      | (1, 0) => b₀ == 1 | (1, 1) => b₁ == 1 | (1, 2) => b₂ == 1
      | (2, 0) => c₀ == 1 | (2, 1) => c₁ == 1 | (2, 2) => c₂ == 1 := rfl

private lemma boolMatrix_isZeroOne {B E : Type*} (p : B → E → Bool) :
    AssociationScheme.IsZeroOneMatrix (Matrix.of fun k e ↦ if p k e then (1 : ℝ) else 0) :=
  fun k e ↦ by by_cases h : p k e <;> simp [h]

private lemma boolMatrix_submatrix_mul_apply {B V₁ V₂ : Type*} [Fintype B]
    (p : B → V₁ × V₂ → Bool) (i i' : V₁) (j j' : V₂) :
    ((submatrixX (Matrix.of fun k e ↦ if p k e then (1 : ℝ) else 0) i)ᵀ *
        submatrixX (Matrix.of fun k e ↦ if p k e then (1 : ℝ) else 0) i') j j' =
      ((Finset.univ.filter fun k : B ↦ p k (i, j) = true ∧ p k (i', j') = true).card : ℝ) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ k : B,
      (submatrixX (Matrix.of fun k e ↦ if p k e then (1 : ℝ) else 0) i)ᵀ j k *
        submatrixX (Matrix.of fun k e ↦ if p k e then (1 : ℝ) else 0) i' k j' =
        if p k (i, j) = true ∧ p k (i', j') = true then (1 : ℝ) else 0 := fun k ↦ by
    by_cases h₁ : p k (i, j) = true <;> by_cases h₂ : p k (i', j') = true <;> simp [h₁, h₂]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma boolMatrix_isSBBDStar_of {B V₁ V₂ : Type*} [Fintype B]
    (p : B → V₁ × V₂ → Bool) {mu lam12 lam21 lam22 : ℕ}
    (hmu : ∀ i : V₁, ∀ j : V₂, (Finset.univ.filter fun k : B ↦ p k (i, j) = true).card = mu)
    (h12 : ∀ i : V₁, ∀ j j' : V₂, j ≠ j' →
      (Finset.univ.filter fun k : B ↦ p k (i, j) = true ∧ p k (i, j') = true).card = lam12)
    (h21 : ∀ i i' : V₁, i ≠ i' → ∀ j : V₂,
      (Finset.univ.filter fun k : B ↦ p k (i, j) = true ∧ p k (i', j) = true).card = lam21)
    (h22 : ∀ i i' : V₁, i ≠ i' → ∀ j j' : V₂, j ≠ j' →
      (Finset.univ.filter fun k : B ↦ p k (i, j) = true ∧ p k (i', j') = true).card = lam22) :
    IsSBBDStar (Matrix.of fun k e ↦ if p k e then (1 : ℝ) else 0) mu lam12 lam21 lam22 := by
  refine ⟨boolMatrix_isZeroOne p, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [boolMatrix_submatrix_mul_apply]
    simpa [and_self] using congr_arg (Nat.cast (R := ℝ)) (hmu i j)
  · intro i j j' hjj'
    rw [boolMatrix_submatrix_mul_apply]
    exact congr_arg (Nat.cast (R := ℝ)) (h12 i j j' hjj')
  · intro i i' hii' j
    rw [boolMatrix_submatrix_mul_apply]
    exact congr_arg (Nat.cast (R := ℝ)) (h21 i i' hii' j)
  · intro i i' hii' j j' hjj'
    rw [boolMatrix_submatrix_mul_apply]
    exact congr_arg (Nat.cast (R := ℝ)) (h22 i i' hii' j j' hjj')

private lemma boolMatrix_isSpanning_of {B V₁ V₂ : Type*} [Fintype V₁]
    (p : B → V₁ × V₂ → Bool)
    (hgrp : ∀ k : B, ∀ i : V₁, ∃ j : V₂, p k (i, j) = true)
    (hcoord : ∀ k : B, ∀ j : V₂, ∃ i : V₁, p k (i, j) = true) :
    IsSpanningDesignMatrix (Matrix.of fun k e ↦ if p k e then (1 : ℝ) else 0) := by
  rw [isSpanningDesignMatrix_iff_of_isZeroOne (boolMatrix_isZeroOne p)]
  refine ⟨fun k i ↦ ?_, fun k j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hgrp k i; exact ⟨j, by simp [hj]⟩
  · obtain ⟨i, hi⟩ := hcoord k j; exact ⟨i, by simp [hi]⟩

private lemma boolMatrix_isGDD_of {B V₁ V₂ : Type*} [Fintype B] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (p : B → V₁ × V₂ → Bool) {r k lam1 lam2 v₁ v₂ : ℕ}
    (hm : Fintype.card V₁ = v₁) (hn : 2 ≤ v₂)
    (hfib : ∀ i : V₁, (Finset.univ.filter fun e : V₁ × V₂ ↦ e.1 = i).card = v₂)
    (hrow : ∀ e : V₁ × V₂, (Finset.univ.filter fun b : B ↦ p b e = true).card = r)
    (hcol : ∀ b : B, (Finset.univ.filter fun e : V₁ × V₂ ↦ p b e = true).card = k)
    (hsame : ∀ e₁ e₂ : V₁ × V₂, e₁ ≠ e₂ → e₁.1 = e₂.1 →
      (Finset.univ.filter fun b : B ↦ p b e₁ = true ∧ p b e₂ = true).card = lam1)
    (hdiff : ∀ e₁ e₂ : V₁ × V₂, e₁.1 ≠ e₂.1 →
      (Finset.univ.filter fun b : B ↦ p b e₁ = true ∧ p b e₂ = true).card = lam2) :
    BlockDesign.IsGroupDivisibleDesign (Prod.fst : V₁ × V₂ → V₁)
      (Matrix.of fun b e ↦ if p b e then (1 : ℝ) else 0)ᵀ r k lam1 lam2 v₁ v₂ := by
  classical
  have hmul : ∀ e₁ e₂ : V₁ × V₂,
      ((Matrix.of fun b e ↦ if p b e then (1 : ℝ) else 0)ᵀ *
        (Matrix.of fun b e ↦ if p b e then (1 : ℝ) else 0)ᵀᵀ) e₁ e₂ =
      ((Finset.univ.filter fun b : B ↦ p b e₁ = true ∧ p b e₂ = true).card : ℝ) :=
    fun e₁ e₂ ↦ by
      have hterm : ∀ b : B,
          (Matrix.of fun b e ↦ if p b e then (1 : ℝ) else 0)ᵀ e₁ b *
            (Matrix.of fun b e ↦ if p b e then (1 : ℝ) else 0)ᵀᵀ b e₂ =
            if p b e₁ = true ∧ p b e₂ = true then (1 : ℝ) else 0 := fun b ↦ by
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        by_cases h₁ : p b e₁ = true <;> by_cases h₂ : p b e₂ = true <;> simp [h₁, h₂]
      rw [Matrix.mul_apply]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine
    { isZeroOne := fun e b ↦ boolMatrix_isZeroOne p b e
      card_groups := hm
      two_le_n := hn
      card_fiber := hfib
      row_sum := fun e ↦ by
        have hterm : ∀ b : B,
            (Matrix.of fun b e ↦ if p b e then (1 : ℝ) else 0)ᵀ e b =
              if p b e = true then (1 : ℝ) else 0 := fun b ↦ by
          simp only [Matrix.transpose_apply, Matrix.of_apply]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hrow e]
      col_sum := fun b ↦ by
        have hterm : ∀ e : V₁ × V₂,
            (Matrix.of fun b e ↦ if p b e then (1 : ℝ) else 0)ᵀ e b =
              if p b e = true then (1 : ℝ) else 0 := fun e ↦ by
          simp only [Matrix.transpose_apply, Matrix.of_apply]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcol b]
      same_group_pair := fun e₁ e₂ hne hfst ↦ by
        rw [hmul]; exact congr_arg (Nat.cast (R := ℝ)) (hsame e₁ e₂ hne hfst)
      diff_group_pair := fun e₁ e₂ hfst ↦ by
        rw [hmul]; exact congr_arg (Nat.cast (R := ℝ)) (hdiff e₁ e₂ hfst) }

/-- Boolean incidence predicate for `ex2DesignMatrix`. -/
def ex2Bit : Fin 9 → Fin 3 × Fin 3 → Bool
  | 0 => row33 0 1 1  1 1 0  1 1 0
  | 1 => row33 1 0 1  0 1 1  0 1 1
  | 2 => row33 1 1 0  1 0 1  1 0 1
  | 3 => row33 0 1 1  0 1 1  1 0 1
  | 4 => row33 1 0 1  1 0 1  1 1 0
  | 5 => row33 1 1 0  1 1 0  0 1 1
  | 6 => row33 0 1 1  1 0 1  0 1 1
  | 7 => row33 1 0 1  1 1 0  1 0 1
  | 8 => row33 1 1 0  0 1 1  1 1 0

/-- Definitional unfolding of `ex2Bit`. -/
lemma ex2Bit_def (k : Fin 9) :
    ex2Bit k = match k with
      | 0 => row33 0 1 1  1 1 0  1 1 0
      | 1 => row33 1 0 1  0 1 1  0 1 1
      | 2 => row33 1 1 0  1 0 1  1 0 1
      | 3 => row33 0 1 1  0 1 1  1 0 1
      | 4 => row33 1 0 1  1 0 1  1 1 0
      | 5 => row33 1 1 0  1 1 0  0 1 1
      | 6 => row33 0 1 1  1 0 1  0 1 1
      | 7 => row33 1 0 1  1 1 0  1 0 1
      | 8 => row33 1 1 0  0 1 1  1 1 0 := rfl

/-- A $9 \times 9$ design matrix realizing a GDD-type $\mathrm{SBBD}(3, 3, 9; (6, 3, 4, 4))$. -/
def ex2DesignMatrix : Matrix (Fin 9) (Fin 3 × Fin 3) ℝ :=
  let r (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) : Fin 3 × Fin 3 → ℝ
    | (0, 0) => a₀ | (0, 1) => a₁ | (0, 2) => a₂
    | (1, 0) => b₀ | (1, 1) => b₁ | (1, 2) => b₂
    | (2, 0) => c₀ | (2, 1) => c₁ | (2, 2) => c₂
  Matrix.of fun k e ↦ match k with
    | 0 => r 0 1 1  1 1 0  1 1 0 e
    | 1 => r 1 0 1  0 1 1  0 1 1 e
    | 2 => r 1 1 0  1 0 1  1 0 1 e
    | 3 => r 0 1 1  0 1 1  1 0 1 e
    | 4 => r 1 0 1  1 0 1  1 1 0 e
    | 5 => r 1 1 0  1 1 0  0 1 1 e
    | 6 => r 0 1 1  1 0 1  0 1 1 e
    | 7 => r 1 0 1  1 1 0  1 0 1 e
    | 8 => r 1 1 0  0 1 1  1 1 0 e

/-- Definitional unfolding of `ex2DesignMatrix`. -/
lemma ex2DesignMatrix_def :
    ex2DesignMatrix =
      let r (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) : Fin 3 × Fin 3 → ℝ
        | (0, 0) => a₀ | (0, 1) => a₁ | (0, 2) => a₂
        | (1, 0) => b₀ | (1, 1) => b₁ | (1, 2) => b₂
        | (2, 0) => c₀ | (2, 1) => c₁ | (2, 2) => c₂
      Matrix.of fun k e ↦ match k with
        | 0 => r 0 1 1  1 1 0  1 1 0 e
        | 1 => r 1 0 1  0 1 1  0 1 1 e
        | 2 => r 1 1 0  1 0 1  1 0 1 e
        | 3 => r 0 1 1  0 1 1  1 0 1 e
        | 4 => r 1 0 1  1 0 1  1 1 0 e
        | 5 => r 1 1 0  1 1 0  0 1 1 e
        | 6 => r 0 1 1  1 0 1  0 1 1 e
        | 7 => r 1 0 1  1 1 0  1 0 1 e
        | 8 => r 1 1 0  0 1 1  1 1 0 e := rfl

private lemma ex2DesignMatrix_eq :
    ex2DesignMatrix = Matrix.of fun k e ↦ if ex2Bit k e then (1 : ℝ) else 0 := by
  ext k ⟨i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise evaluation of `ex2DesignMatrix`. -/
@[simp, grind =]
lemma ex2DesignMatrix_apply (k : Fin 9) (e : Fin 3 × Fin 3) :
    ex2DesignMatrix k e = if ex2Bit k e then (1 : ℝ) else 0 := by
  rw [ex2DesignMatrix_eq, Matrix.of_apply]

/-- `ex2DesignMatrix` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_ex2DesignMatrix : AssociationScheme.IsZeroOneMatrix ex2DesignMatrix := by
  rw [ex2DesignMatrix_eq]; exact boolMatrix_isZeroOne ex2Bit

/-- `ex2DesignMatrix` is a GDD-type $\mathrm{SBBD}(3, 3, 9; (6, 3, 4, 4))$. -/
theorem isGDDTypeSBBD_ex2DesignMatrix : IsGDDTypeSBBD ex2DesignMatrix 6 3 4 4 := by
  rw [ex2DesignMatrix_eq]
  exact ⟨⟨boolMatrix_isSBBDStar_of ex2Bit (by decide) (by decide) (by decide) (by decide),
    boolMatrix_isSpanning_of ex2Bit (by decide) (by decide)⟩, rfl⟩

/-- Exact Kronecker formula for the information matrix of `ex2DesignMatrix`:
$X^\top X = I_3 \otimes (3 I_3 + 3 J_3) + (J_3 - I_3) \otimes (4 J_3)$. -/
theorem ex2DesignMatrix_transpose_mul :
    ex2DesignMatrixᵀ * ex2DesignMatrix =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ
          ((3 : ℝ) • 1 + (3 : ℝ) • AssociationScheme.allOnes (Fin 3) ℝ) +
        (AssociationScheme.allOnes (Fin 3) ℝ - 1) ⊗ₖ
          ((4 : ℝ) • AssociationScheme.allOnes (Fin 3) ℝ) := by
  have hk := isGDDTypeSBBD_ex2DesignMatrix.1.1.transpose_mul_eq_kronecker
  rw [hk]
  norm_num

/-- Boolean incidence predicate for `ex3BeforeMatrix`. -/
def ex3BeforeBit : Fin 9 → Fin 3 × Fin 3 → Bool
  | 0 => row33 0 1 1  0 1 1  0 1 1
  | 1 => row33 1 0 1  1 0 1  1 0 1
  | 2 => row33 1 1 0  1 1 0  1 1 0
  | 3 => row33 1 0 1  1 1 0  0 1 1
  | 4 => row33 0 1 1  1 0 1  1 1 0
  | 5 => row33 1 1 0  0 1 1  1 0 1
  | 6 => row33 1 1 0  1 0 1  0 1 1
  | 7 => row33 0 1 1  1 1 0  1 0 1
  | 8 => row33 1 0 1  0 1 1  1 1 0

/-- Definitional unfolding of `ex3BeforeBit`. -/
lemma ex3BeforeBit_def (k : Fin 9) :
    ex3BeforeBit k = match k with
      | 0 => row33 0 1 1  0 1 1  0 1 1
      | 1 => row33 1 0 1  1 0 1  1 0 1
      | 2 => row33 1 1 0  1 1 0  1 1 0
      | 3 => row33 1 0 1  1 1 0  0 1 1
      | 4 => row33 0 1 1  1 0 1  1 1 0
      | 5 => row33 1 1 0  0 1 1  1 0 1
      | 6 => row33 1 1 0  1 0 1  0 1 1
      | 7 => row33 0 1 1  1 1 0  1 0 1
      | 8 => row33 1 0 1  0 1 1  1 1 0 := rfl

/-- Boolean incidence predicate for `ex3AfterMatrix`. -/
def ex3AfterBit : Fin 9 → Fin 3 × Fin 3 → Bool
  | 0 => row33 0 1 1  0 1 1  1 0 1
  | 1 => row33 1 0 1  1 0 1  1 1 0
  | 2 => row33 1 1 0  1 1 0  0 1 1
  | 3 => row33 1 0 1  1 1 0  1 0 1
  | 4 => row33 0 1 1  1 0 1  0 1 1
  | 5 => row33 1 1 0  0 1 1  1 1 0
  | 6 => row33 1 1 0  1 0 1  1 0 1
  | 7 => row33 0 1 1  1 1 0  1 1 0
  | 8 => row33 1 0 1  0 1 1  0 1 1

/-- Definitional unfolding of `ex3AfterBit`. -/
lemma ex3AfterBit_def (k : Fin 9) :
    ex3AfterBit k = match k with
      | 0 => row33 0 1 1  0 1 1  1 0 1
      | 1 => row33 1 0 1  1 0 1  1 1 0
      | 2 => row33 1 1 0  1 1 0  0 1 1
      | 3 => row33 1 0 1  1 1 0  1 0 1
      | 4 => row33 0 1 1  1 0 1  0 1 1
      | 5 => row33 1 1 0  0 1 1  1 1 0
      | 6 => row33 1 1 0  1 0 1  1 0 1
      | 7 => row33 0 1 1  1 1 0  1 1 0
      | 8 => row33 1 0 1  0 1 1  0 1 1 := rfl

/-- Design matrix of the non-spanning $\mathrm{GD}_{3, 4}(6, 3; 9)$ constructed from
$\mathrm{AG}(2, 3)$. -/
def ex3BeforeMatrix : Matrix (Fin 9) (Fin 3 × Fin 3) ℝ :=
  let r (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) : Fin 3 × Fin 3 → ℝ
    | (0, 0) => a₀ | (0, 1) => a₁ | (0, 2) => a₂
    | (1, 0) => b₀ | (1, 1) => b₁ | (1, 2) => b₂
    | (2, 0) => c₀ | (2, 1) => c₁ | (2, 2) => c₂
  Matrix.of fun k e ↦ match k with
    | 0 => r 0 1 1  0 1 1  0 1 1 e
    | 1 => r 1 0 1  1 0 1  1 0 1 e
    | 2 => r 1 1 0  1 1 0  1 1 0 e
    | 3 => r 1 0 1  1 1 0  0 1 1 e
    | 4 => r 0 1 1  1 0 1  1 1 0 e
    | 5 => r 1 1 0  0 1 1  1 0 1 e
    | 6 => r 1 1 0  1 0 1  0 1 1 e
    | 7 => r 0 1 1  1 1 0  1 0 1 e
    | 8 => r 1 0 1  0 1 1  1 1 0 e

/-- Definitional unfolding of `ex3BeforeMatrix`. -/
lemma ex3BeforeMatrix_def :
    ex3BeforeMatrix =
      let r (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) : Fin 3 × Fin 3 → ℝ
        | (0, 0) => a₀ | (0, 1) => a₁ | (0, 2) => a₂
        | (1, 0) => b₀ | (1, 1) => b₁ | (1, 2) => b₂
        | (2, 0) => c₀ | (2, 1) => c₁ | (2, 2) => c₂
      Matrix.of fun k e ↦ match k with
        | 0 => r 0 1 1  0 1 1  0 1 1 e
        | 1 => r 1 0 1  1 0 1  1 0 1 e
        | 2 => r 1 1 0  1 1 0  1 1 0 e
        | 3 => r 1 0 1  1 1 0  0 1 1 e
        | 4 => r 0 1 1  1 0 1  1 1 0 e
        | 5 => r 1 1 0  0 1 1  1 0 1 e
        | 6 => r 1 1 0  1 0 1  0 1 1 e
        | 7 => r 0 1 1  1 1 0  1 0 1 e
        | 8 => r 1 0 1  0 1 1  1 1 0 e := rfl

private lemma ex3BeforeMatrix_eq :
    ex3BeforeMatrix = Matrix.of fun k e ↦ if ex3BeforeBit k e then (1 : ℝ) else 0 := by
  ext k ⟨i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise evaluation of `ex3BeforeMatrix`. -/
@[simp, grind =]
lemma ex3BeforeMatrix_apply (k : Fin 9) (e : Fin 3 × Fin 3) :
    ex3BeforeMatrix k e = if ex3BeforeBit k e then (1 : ℝ) else 0 := by
  rw [ex3BeforeMatrix_eq, Matrix.of_apply]

/-- `ex3BeforeMatrix` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_ex3BeforeMatrix : AssociationScheme.IsZeroOneMatrix ex3BeforeMatrix := by
  rw [ex3BeforeMatrix_eq]; exact boolMatrix_isZeroOne ex3BeforeBit

/-- Design matrix obtained from `ex3BeforeMatrix` by cyclically permuting the third group via
`0 ↦ 1 ↦ 2 ↦ 0`. -/
def ex3AfterMatrix : Matrix (Fin 9) (Fin 3 × Fin 3) ℝ :=
  let r (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) : Fin 3 × Fin 3 → ℝ
    | (0, 0) => a₀ | (0, 1) => a₁ | (0, 2) => a₂
    | (1, 0) => b₀ | (1, 1) => b₁ | (1, 2) => b₂
    | (2, 0) => c₀ | (2, 1) => c₁ | (2, 2) => c₂
  Matrix.of fun k e ↦ match k with
    | 0 => r 0 1 1  0 1 1  1 0 1 e
    | 1 => r 1 0 1  1 0 1  1 1 0 e
    | 2 => r 1 1 0  1 1 0  0 1 1 e
    | 3 => r 1 0 1  1 1 0  1 0 1 e
    | 4 => r 0 1 1  1 0 1  0 1 1 e
    | 5 => r 1 1 0  0 1 1  1 1 0 e
    | 6 => r 1 1 0  1 0 1  1 0 1 e
    | 7 => r 0 1 1  1 1 0  1 1 0 e
    | 8 => r 1 0 1  0 1 1  0 1 1 e

/-- Definitional unfolding of `ex3AfterMatrix`. -/
lemma ex3AfterMatrix_def :
    ex3AfterMatrix =
      let r (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) : Fin 3 × Fin 3 → ℝ
        | (0, 0) => a₀ | (0, 1) => a₁ | (0, 2) => a₂
        | (1, 0) => b₀ | (1, 1) => b₁ | (1, 2) => b₂
        | (2, 0) => c₀ | (2, 1) => c₁ | (2, 2) => c₂
      Matrix.of fun k e ↦ match k with
        | 0 => r 0 1 1  0 1 1  1 0 1 e
        | 1 => r 1 0 1  1 0 1  1 1 0 e
        | 2 => r 1 1 0  1 1 0  0 1 1 e
        | 3 => r 1 0 1  1 1 0  1 0 1 e
        | 4 => r 0 1 1  1 0 1  0 1 1 e
        | 5 => r 1 1 0  0 1 1  1 1 0 e
        | 6 => r 1 1 0  1 0 1  1 0 1 e
        | 7 => r 0 1 1  1 1 0  1 1 0 e
        | 8 => r 1 0 1  0 1 1  0 1 1 e := rfl

private lemma ex3AfterMatrix_eq :
    ex3AfterMatrix = Matrix.of fun k e ↦ if ex3AfterBit k e then (1 : ℝ) else 0 := by
  ext k ⟨i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise evaluation of `ex3AfterMatrix`. -/
@[simp, grind =]
lemma ex3AfterMatrix_apply (k : Fin 9) (e : Fin 3 × Fin 3) :
    ex3AfterMatrix k e = if ex3AfterBit k e then (1 : ℝ) else 0 := by
  rw [ex3AfterMatrix_eq, Matrix.of_apply]

/-- `ex3AfterMatrix` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_ex3AfterMatrix : AssociationScheme.IsZeroOneMatrix ex3AfterMatrix := by
  rw [ex3AfterMatrix_eq]; exact boolMatrix_isZeroOne ex3AfterBit

/-- The $3$-cycle permutation on `Fin 3` sending `0 ↦ 1`, `1 ↦ 2`, and `2 ↦ 0`. -/
def ex3Cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Definitional unfolding of `ex3Cycle`. -/
lemma ex3Cycle_def : ex3Cycle = Equiv.swap 0 1 * Equiv.swap 1 2 := rfl

/-- Evaluation of `ex3Cycle` on `Fin 3`. -/
@[simp, grind =]
lemma ex3Cycle_apply (j : Fin 3) : ex3Cycle j = j + 1 := by
  fin_cases j <;> decide

/-- `ex3BeforeMatrixᵀ` is the incidence matrix of a $\mathrm{GD}_{3, 4}(6, 3; 9)$. -/
theorem isGroupDivisibleDesign_ex3BeforeMatrix :
    BlockDesign.IsGroupDivisibleDesign (Prod.fst : Fin 3 × Fin 3 → Fin 3)
      ex3BeforeMatrixᵀ 6 6 3 4 3 3 := by
  rw [ex3BeforeMatrix_eq]
  exact boolMatrix_isGDD_of ex3BeforeBit (by simp) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `ex3BeforeMatrix` fails the spanning condition (its first block misses coordinate `0` in all
three groups). -/
theorem not_isSpanningDesignMatrix_ex3BeforeMatrix :
    ¬ IsSpanningDesignMatrix ex3BeforeMatrix := by
  intro ⟨_, hsum⟩
  have h0 := hsum 0 0
  have hval : (∑ i : Fin 3, submatrixX ex3BeforeMatrix i) 0 0 = 0 := by
    rw [ex3BeforeMatrix_eq, Matrix.sum_apply, Fin.sum_univ_three]
    simp [ex3BeforeBit, row33]
  exact h0 hval

/-- Applying `ex3Cycle` to group `2` of `ex3BeforeMatrix` yields `ex3AfterMatrix`. -/
theorem ex3AfterMatrix_eq_permuteGroupMatrix :
    ex3AfterMatrix = permuteGroupMatrix ex3BeforeMatrix 2 ex3Cycle := by
  rw [ex3AfterMatrix_eq, ex3BeforeMatrix_eq]
  have h : ∀ (k : Fin 9) (i j : Fin 3),
      ex3AfterBit k (i, j) =
        if i = 2 then ex3BeforeBit k (2, ex3Cycle.symm j) else ex3BeforeBit k (i, j) := by
    decide
  ext k ⟨i, j⟩
  simp only [permuteGroupMatrix_apply, Matrix.of_apply]
  rw [h k i j]
  split_ifs <;> rfl

/-- `ex3AfterMatrixᵀ` is a $\mathrm{GD}_{3, 4}(6, 3; 9)$ with the exact same GDD parameters as
`ex3BeforeMatrixᵀ`. -/
theorem isGroupDivisibleDesign_ex3AfterMatrix :
    BlockDesign.IsGroupDivisibleDesign (Prod.fst : Fin 3 × Fin 3 → Fin 3)
      ex3AfterMatrixᵀ 6 6 3 4 3 3 := by
  rw [ex3AfterMatrix_eq_permuteGroupMatrix]
  exact isGroupDivisibleDesign_permuteGroupMatrix isGroupDivisibleDesign_ex3BeforeMatrix 2 ex3Cycle

/-- `ex3AfterMatrix` satisfies the spanning condition and is a GDD-type
$\mathrm{SBBD}(3, 3, 9; (6, 3, 4, 4))$. -/
theorem isGDDTypeSBBD_ex3AfterMatrix : IsGDDTypeSBBD ex3AfterMatrix 6 3 4 4 :=
  isGDDTypeSBBD_of_isGroupDivisibleDesign isGroupDivisibleDesign_ex3AfterMatrix
    (by
      intro k i
      have h : ∀ k : Fin 9, ∀ i : Fin 3, ∃ j : Fin 3, ex3AfterBit k (i, j) = true := by decide
      obtain ⟨j, hj⟩ := h k i
      rw [ex3AfterMatrix_eq]
      exact ⟨j, by simp [hj]⟩)
    (by
      intro k j
      have h : ∀ k : Fin 9, ∀ j : Fin 3, ∃ i : Fin 3, ex3AfterBit k (i, j) = true := by decide
      obtain ⟨i, hi⟩ := h k j
      rw [ex3AfterMatrix_eq]
      exact ⟨i, by simp [hi]⟩)

/-- `ex3BeforeMatrix` and `ex3AfterMatrix` share the exact same information matrix $X^\top X$. -/
theorem ex3BeforeMatrix_transpose_mul_eq_ex3AfterMatrix :
    ex3BeforeMatrixᵀ * ex3BeforeMatrix = ex3AfterMatrixᵀ * ex3AfterMatrix := by
  rw [ex3AfterMatrix_eq_permuteGroupMatrix]
  exact (isGroupDivisibleDesign_permuteGroupMatrix_transpose_mul
    isGroupDivisibleDesign_ex3BeforeMatrix 2 ex3Cycle).symm

/-- Exact Kronecker formula for the shared information matrix of `ex3BeforeMatrix` and
`ex3AfterMatrix`. -/
theorem ex3AfterMatrix_transpose_mul :
    ex3AfterMatrixᵀ * ex3AfterMatrix =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ
          ((3 : ℝ) • 1 + (3 : ℝ) • AssociationScheme.allOnes (Fin 3) ℝ) +
        (AssociationScheme.allOnes (Fin 3) ℝ - 1) ⊗ₖ
          ((4 : ℝ) • AssociationScheme.allOnes (Fin 3) ℝ) := by
  have hk := isGDDTypeSBBD_ex3AfterMatrix.1.1.transpose_mul_eq_kronecker
  rw [hk]
  norm_num

end ConcreteExamples

end Papers.arxiv_2308_16402
