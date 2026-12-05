module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoko Chisaki, Ryoh Fuji-Hara, Nobuko
   Miyamoto, "Optimality and Constructions of Spanning Bipartite Block Designs",
   arXiv:2308.16401 (v1), https://arxiv.org/abs/2308.16401v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Papers.arxiv_2308_16401.Basic

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Constructions of Spanning Bipartite Block Designs via $(r, \lambda)$-Designs and Ordered Designs

This module formalizes under standard Lean axioms the combinatorial construction of spanning
bipartite block designs ($\mathrm{SBBD}^*$ and $\mathrm{SBBD}$) from regular pairwise balanced
designs ($(r, \lambda)$-designs) and strength-$2$ ordered designs $\mathrm{OD}_\eta(s, n)$, together
with finite-field prime-power existence, permutation invariance, stacked multi-permutation designs,
and concrete design verifications.

## Main declarations

- **$(r, \lambda)$-designs and incidence matrices**:
  `Papers.arxiv_2308_16401.IsRLambdaDesign`, `Papers.arxiv_2308_16401.incidenceMatrix`,
  `Papers.arxiv_2308_16401.IsRLambdaDesign.transpose_mul_incidenceMatrix`,
  `Papers.arxiv_2308_16401.IsRLambdaDesign.sum_row_vecMulVec_self`,
  `Papers.arxiv_2308_16401.IsRLambdaDesign.sum_row_vecMulVec_all`.
- **Ordered designs, orthogonal arrays, stacking, and prime-power existence**:
  `Papers.arxiv_2308_16401.IsOrderedDesign`,
  `Papers.arxiv_2308_16401.IsOrderedDesign.card_filter_col_eq`,
  `Papers.arxiv_2308_16401.stackOrderedDesign`, `Papers.arxiv_2308_16401.IsOrderedDesign.stack`,
  `Papers.arxiv_2308_16401.IsOrthogonalArray`,
  `Papers.arxiv_2308_16401.exists_isOrderedDesign_one_of_isOrthogonalArray`,
  `Papers.arxiv_2308_16401.fieldOrthogonalArray`, `Papers.arxiv_2308_16401.fieldOrderedDesign`,
  `Papers.arxiv_2308_16401.isOrderedDesign_fieldOrderedDesign`,
  `Papers.arxiv_2308_16401.exists_isOrderedDesign_one_of_isPrimePow`,
  `Papers.arxiv_2308_16401.exists_isOrderedDesign_one_card_of_isPrimePow`,
  `Papers.arxiv_2308_16401.example44OD`, `Papers.arxiv_2308_16401.isOrderedDesign_example44OD`.
- **Constructed bipartite blocks and $\mathrm{SBBD}^*$ / $\mathrm{SBBD}$ main theorems**:
  `Papers.arxiv_2308_16401.constructedBlocks`,
  `Papers.arxiv_2308_16401.designMatrix_constructedBlocks_apply`,
  `Papers.arxiv_2308_16401.designSubmatrix_constructedBlocks_row`,
  `Papers.arxiv_2308_16401.constructedParams`,
  `Papers.arxiv_2308_16401.isSBBDStar_constructedBlocks`,
  `Papers.arxiv_2308_16401.isSBBDStarWithParams_constructedBlocks`,
  `Papers.arxiv_2308_16401.isSpanningBipartiteBlock_constructedBlocks`,
  `Papers.arxiv_2308_16401.isSBBD_constructedBlocks`,
  `Papers.arxiv_2308_16401.isSBBDWithParams_constructedBlocks`.
- **Permutation matrices and multi-permutation stacked designs**:
  `Papers.arxiv_2308_16401.permMatrix`, `Papers.arxiv_2308_16401.permutedDesignMatrix`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar.gram_permutedDesignMatrix_eq`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar.of_permutedDesignMatrix`,
  `Papers.arxiv_2308_16401.IsMatrixSBBD.of_permutedDesignMatrix`,
  `Papers.arxiv_2308_16401.stackedPermutedDesignMatrix`,
  `Papers.arxiv_2308_16401.IsMatrixSBBD.of_stackedPermutedDesignMatrix`,
  `Papers.arxiv_2308_16401.isSBBDWithParams_stackedPermutedConstructedBlocks`.
- **Concrete $\mathrm{SBBD}(4, 3, 12 ; (9, 6, 6, 7))$ benchmark example**:
  `Papers.arxiv_2308_16401.example48Blocks`, `Papers.arxiv_2308_16401.example48OD`,
  `Papers.arxiv_2308_16401.isSBBDWithParams_example48`,
  `Papers.arxiv_2308_16401.gram_example48`.

## Source correspondence

Corresponds to `arXiv:2308.16401v1` (`SBBD.tex`), Section 4.1: Definition 4.1 ($(r, \lambda)$-design
and $H^T H = r I_v + \lambda(J_v - I_v)$), Definition 4.2 (ordered design $\mathrm{OD}_\eta(s, n)$
and orthogonal array bridge), Property 4.3, Example 4.4, Lemma 4.5 (, , , line
669), Theorem 4.6 (, line 700), Corollary 4.7 (line 733) and stacked
$u$-permutation designs $X^{(I, P_1, \ldots, P_{u-1})}$, Corollary 4.8 (, line
769), and Example 4.9 (lines 778--846).

## Formalization Notes

In `arXiv:2308.16401v1`, the displayed Kronecker product at the end of Example 4.9 (lines 842--843
of `SBBD.tex`) writes outer factors $I_3$ and $J_3 - I_3$ (giving a $9 \times 9$ matrix) rather than
$I_4$ and $J_4 - I_4$ for the $12 \times 12$ information matrix $X^T X$ of
$\mathrm{SBBD}(4, 3, 12 ; (9, 6, 6, 7))$; `gram_example48` proves the $12 \times 12$ identity with
outer index `Fin 4`, and `example48_gram_outer_dim` records $12 \ne 9$.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2308_16401

/-! ### 1. $(r, \lambda)$-Designs, Incidence Matrices, and Outer-Product Identities -/

section RLambdaDesigns

/-- A finite collection of nonempty subsets `blocks : B → Finset V` is an *$(r, \lambda)$-design* if
every point in `V` lies in `r` blocks and every pair of distinct points in `V` lies together in
`lam` blocks. -/
def IsRLambdaDesign {V B : Type*} [Fintype B]
    (blocks : B → Finset V) (r lam : ℕ) : Prop :=
  (∀ i : B, (blocks i).Nonempty) ∧
    (∀ x : V,
      (by classical exact ((Finset.univ : Finset B).filter (fun i ↦ x ∈ blocks i)).card) = r) ∧
    ∀ x y : V, x ≠ y →
      (by classical exact
        ((Finset.univ : Finset B).filter (fun i ↦ x ∈ blocks i ∧ y ∈ blocks i)).card) = lam

theorem isRLambdaDesign_def {V B : Type*} [Fintype B]
    (blocks : B → Finset V) (r lam : ℕ) :
    IsRLambdaDesign blocks r lam = ((∀ i : B, (blocks i).Nonempty) ∧
      (∀ x : V,
        (by classical exact ((Finset.univ : Finset B).filter (fun i ↦ x ∈ blocks i)).card) = r) ∧
      ∀ x y : V, x ≠ y →
        (by classical exact
          ((Finset.univ : Finset B).filter (fun i ↦ x ∈ blocks i ∧ y ∈ blocks i)).card) = lam) :=
  rfl

@[simp, grind =] theorem isRLambdaDesign_iff {V B : Type*} [Fintype B] [DecidableEq V]
    {blocks : B → Finset V} {r lam : ℕ} :
    IsRLambdaDesign blocks r lam ↔
      (∀ i : B, (blocks i).Nonempty) ∧
        (∀ x : V, (Finset.univ.filter fun i ↦ x ∈ blocks i).card = r) ∧
        ∀ x y : V, x ≠ y → (Finset.univ.filter fun i ↦ x ∈ blocks i ∧ y ∈ blocks i).card = lam := by
  rw [isRLambdaDesign_def]
  refine and_congr_right' (and_congr
    (forall_congr' fun _ ↦ by rw [Finset.filter_congr_decidable])
    (forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by rw [Finset.filter_congr_decidable]))

/-- Every block of an `IsRLambdaDesign` is nonempty. -/
theorem IsRLambdaDesign.block_nonempty {V B : Type*} [Fintype B]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) (i : B) :
    (blocks i).Nonempty := h.1 i

/-- Each point `x : V` belongs to `r` blocks of an $(r, \lambda)$-design. -/
theorem IsRLambdaDesign.card_filter_mem_eq {V B : Type*} [Fintype B] [DecidableEq V]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) (x : V) :
    (Finset.univ.filter fun i ↦ x ∈ blocks i).card = r := (isRLambdaDesign_iff.mp h).2.1 x

/-- Any two distinct points `x ≠ y` in `V` belong together to `lam` blocks. -/
theorem IsRLambdaDesign.card_filter_pair_eq {V B : Type*} [Fintype B] [DecidableEq V]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) {x y : V} (hxy : x ≠ y) :
    (Finset.univ.filter fun i ↦ x ∈ blocks i ∧ y ∈ blocks i).card = lam :=
  (isRLambdaDesign_iff.mp h).2.2 x y hxy

/-- When `B` is nonempty, an $(r, \lambda)$-design has `0 < r`. -/
theorem IsRLambdaDesign.r_pos {V B : Type*} [Fintype B] [Nonempty B]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) : 0 < r := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty B›; obtain ⟨x₀, hx₀⟩ := h.block_nonempty i₀
  rw [← h.card_filter_mem_eq x₀, Finset.card_pos]
  exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hx₀⟩⟩

/-- On a nonempty point set `V`, the replication number `r` is at most `Fintype.card B`. -/
theorem IsRLambdaDesign.r_le_card_blocks {V B : Type*} [Fintype B] [Nonempty V]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) :
    r ≤ Fintype.card B := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›; rw [← h.card_filter_mem_eq x]; exact Finset.card_filter_le _ _

/-- When `V` has at least two distinct points, `lam ≤ r`. -/
theorem IsRLambdaDesign.lam_le_r {V B : Type*} [Fintype B] [Nontrivial V]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) : lam ≤ r := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  rw [← h.card_filter_pair_eq hxy, ← h.card_filter_mem_eq x]
  exact Finset.card_le_card fun _ hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩

/-- When `V` has at least two distinct points, `lam ≤ r ^ 2`. -/
theorem IsRLambdaDesign.lam_le_r_sq {V B : Type*} [Fintype B] [Nontrivial V]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) : lam ≤ r ^ 2 :=
  le_trans h.lam_le_r (Nat.le_self_pow (by decide) r)

/-- The $(0, 1)$-incidence matrix $H \in R^{B \times V}$ of `blocks : B → Finset V`, with entry `1`
at `(i, a)` if `a ∈ blocks i` and `0` otherwise. -/
noncomputable def incidenceMatrix (R : Type*) [Zero R] [One R] {V B : Type*}
    (blocks : B → Finset V) : Matrix B V R :=
  have := Classical.propDecidable
  Matrix.of fun i a ↦ if a ∈ blocks i then 1 else 0

theorem incidenceMatrix_def (R : Type*) [Zero R] [One R] {V B : Type*} (blocks : B → Finset V) :
    incidenceMatrix R blocks =
      (have := Classical.propDecidable
      Matrix.of fun i a ↦ if a ∈ blocks i then 1 else 0) := rfl

theorem incidenceMatrix_apply (R : Type*) [Zero R] [One R] {V B : Type*} [DecidableEq V]
    (blocks : B → Finset V) (i : B) (a : V) :
    incidenceMatrix R blocks i a = if a ∈ blocks i then 1 else 0 := by
  rw [incidenceMatrix_def, Matrix.of_apply]; congr

@[simp, grind =] theorem incidenceMatrix_apply_of_mem (R : Type*) [Zero R] [One R] {V B : Type*}
    (blocks : B → Finset V) {i : B} {a : V} (h : a ∈ blocks i) :
    incidenceMatrix R blocks i a = 1 := by classical simp [incidenceMatrix_apply, h]

@[simp, grind =] theorem incidenceMatrix_apply_of_notMem (R : Type*) [Zero R] [One R] {V B : Type*}
    (blocks : B → Finset V) {i : B} {a : V} (h : a ∉ blocks i) :
    incidenceMatrix R blocks i a = 0 := by classical simp [incidenceMatrix_apply, h]

@[simp, grind =] theorem incidenceMatrix_apply_sq {R : Type*} [Semiring R] {V B : Type*}
    (blocks : B → Finset V) (i : B) (a : V) :
    (incidenceMatrix R blocks i a) ^ 2 = incidenceMatrix R blocks i a := by
  classical rw [incidenceMatrix_apply]; split_ifs <;> simp

/-- Every `incidenceMatrix` is a $(0, 1)$-matrix. -/
theorem isZeroOneMatrix_incidenceMatrix (R : Type*) [Zero R] [One R] {V B : Type*}
    (blocks : B → Finset V) : IsZeroOneMatrix (incidenceMatrix R blocks) := by
  classical
  rw [isZeroOneMatrix_iff]; intro i a; rw [incidenceMatrix_apply]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Over a carrier with `1 ≠ 0`, any nonempty block `blocks i` has a nonzero row in
`incidenceMatrix R blocks`. -/
theorem row_incidenceMatrix_ne_zero {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {V B : Type*}
    {blocks : B → Finset V} {i : B} (hi : (blocks i).Nonempty) :
    incidenceMatrix R blocks i ≠ 0 := by
  obtain ⟨a, ha⟩ := hi; intro hzero
  have ha0 : incidenceMatrix R blocks i a = 0 := congr_fun hzero a
  rw [incidenceMatrix_apply_of_mem R blocks ha] at ha0; exact one_ne_zero ha0

/-- Row sum of `incidenceMatrix R blocks` at block `i` equals `((blocks i).card : R)`. -/
theorem sum_row_incidenceMatrix (R : Type*) [AddCommMonoidWithOne R] {V B : Type*} [Fintype V]
    (blocks : B → Finset V) (i : B) :
    ∑ a : V, incidenceMatrix R blocks i a = ((blocks i).card : R) := by
  classical
  simp_rw [incidenceMatrix_apply]; rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset V).filter (fun a ↦ a ∈ blocks i) = blocks i := by ext a; simp
  rw [hfilt, Finset.sum_const, nsmul_one]

/-- Column sum of `incidenceMatrix R blocks` at point `x` in an $(r, \lambda)$-design equals `r`. -/
theorem IsRLambdaDesign.sum_col_incidenceMatrix (R : Type*) [AddCommMonoidWithOne R]
    {V B : Type*} [Fintype B] {blocks : B → Finset V} {r lam : ℕ}
    (h : IsRLambdaDesign blocks r lam) (x : V) :
    ∑ i : B, incidenceMatrix R blocks i x = (r : R) := by
  classical
  simp_rw [incidenceMatrix_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, h.card_filter_mem_eq x]

/-- General outer-product decomposition $A^T C = \sum_i \mathbf{a}_i^T \mathbf{c}_i$ of a matrix
product into row `vecMulVec` summands. -/
theorem sum_row_vecMulVec_eq_transpose_mul {R m n : Type*} [Fintype m] [Semiring R]
    (A C : Matrix m n R) : ∑ i : m, Matrix.vecMulVec (A i) (C i) = Aᵀ * C := by
  ext x y; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- For an $(r, \lambda)$-design, $H^T H = r I_V + \lambda (J_V - I_V)$. -/
theorem IsRLambdaDesign.transpose_mul_incidenceMatrix (R : Type*) [Ring R]
    {V B : Type*} [Fintype B] [DecidableEq V]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) :
    (incidenceMatrix R blocks)ᵀ * incidenceMatrix R blocks =
      completelySymmetricMatrix V (r : R) (lam : R) := by
  ext x y
  have hsum : ((incidenceMatrix R blocks)ᵀ * incidenceMatrix R blocks) x y =
      (((Finset.univ : Finset B).filter (fun i ↦ x ∈ blocks i ∧ y ∈ blocks i)).card : R) := by
    rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, incidenceMatrix_apply, incidenceMatrix_apply]
    split_ifs <;> simp_all
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy
    have hdiag : (Finset.univ.filter fun i ↦ x ∈ blocks i ∧ x ∈ blocks i) =
        Finset.univ.filter fun i ↦ x ∈ blocks i := by ext i; simp
    rw [hdiag, h.card_filter_mem_eq x, completelySymmetricMatrix_apply_diag]
  · rw [h.card_filter_pair_eq hxy, completelySymmetricMatrix_apply_offDiag V _ _ hxy]

/-- Outer-product self-sum identity $\sum_{i \in B} \mathbf{h}_i^T \mathbf{h}_i =
r I_V + \lambda (J_V - I_V)$ for the row vectors of `incidenceMatrix R blocks`. -/
theorem IsRLambdaDesign.sum_row_vecMulVec_self (R : Type*) [Ring R]
    {V B : Type*} [Fintype B] [DecidableEq V]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) :
    ∑ i : B, Matrix.vecMulVec (incidenceMatrix R blocks i) (incidenceMatrix R blocks i) =
      completelySymmetricMatrix V (r : R) (lam : R) := by
  rw [sum_row_vecMulVec_eq_transpose_mul, h.transpose_mul_incidenceMatrix R]

/-- All-pairs outer-product sum identity $\sum_{i \in B} \sum_{j \in B} \mathbf{h}_i^T \mathbf{h}_j
= r^2 J_V$ for the row vectors of `incidenceMatrix R blocks`. -/
theorem IsRLambdaDesign.sum_row_vecMulVec_all (R : Type*) [Ring R]
    {V B : Type*} [Fintype B]
    {blocks : B → Finset V} {r lam : ℕ} (h : IsRLambdaDesign blocks r lam) :
    ∑ i : B, ∑ j : B, Matrix.vecMulVec (incidenceMatrix R blocks i) (incidenceMatrix R blocks j) =
      ((r : R) ^ 2) • allOnesMatrix V R := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, allOnesMatrix_apply,
    smul_eq_mul, mul_one, sq]
  rw [← Finset.sum_mul_sum, h.sum_col_incidenceMatrix R x, h.sum_col_incidenceMatrix R y]

end RLambdaDesigns

/-! ### 2. Ordered Designs, Orthogonal Arrays, Stacking, and Prime-Power Existence -/

section OrderedDesigns

section Predicates
variable {R_idx C_idx Sym : Type*} [Fintype R_idx] [Fintype C_idx] [Fintype Sym]

/-- An array `M : R_idx → C_idx → Sym` is a strength-$2$ *ordered design* $\mathrm{OD}_\eta(s, n)$
if `0 < η`, `2 ≤ s ≤ n`, `M` has size `η * (n ^ 2 - n) × s` over an `n`-element symbol set `Sym`,
every row of `M` is injective, and in any two distinct columns every ordered pair of distinct
symbols appears in `η` rows. -/
def IsOrderedDesign (M : R_idx → C_idx → Sym) (η s n : ℕ) : Prop :=
  0 < η ∧ Fintype.card C_idx = s ∧ Fintype.card Sym = n ∧ 2 ≤ s ∧ s ≤ n ∧
    Fintype.card R_idx = η * (n ^ 2 - n) ∧ (∀ p : R_idx, Function.Injective (M p)) ∧
    ∀ q₁ q₂ : C_idx, q₁ ≠ q₂ → ∀ x y : Sym, x ≠ y →
      (by classical exact
        ((Finset.univ : Finset R_idx).filter (fun p ↦ M p q₁ = x ∧ M p q₂ = y)).card) = η

theorem isOrderedDesign_def (M : R_idx → C_idx → Sym) (η s n : ℕ) :
    IsOrderedDesign M η s n =
      (0 < η ∧ Fintype.card C_idx = s ∧ Fintype.card Sym = n ∧ 2 ≤ s ∧ s ≤ n ∧
        Fintype.card R_idx = η * (n ^ 2 - n) ∧ (∀ p : R_idx, Function.Injective (M p)) ∧
        ∀ q₁ q₂ : C_idx, q₁ ≠ q₂ → ∀ x y : Sym, x ≠ y →
          (by classical exact
            ((Finset.univ : Finset R_idx).filter (fun p ↦ M p q₁ = x ∧ M p q₂ = y)).card) = η) :=
  rfl

@[simp, grind =] theorem isOrderedDesign_iff [DecidableEq Sym]
    {M : R_idx → C_idx → Sym} {η s n : ℕ} :
    IsOrderedDesign M η s n ↔
      0 < η ∧ Fintype.card C_idx = s ∧ Fintype.card Sym = n ∧ 2 ≤ s ∧ s ≤ n ∧
        Fintype.card R_idx = η * (n ^ 2 - n) ∧ (∀ p : R_idx, Function.Injective (M p)) ∧
        ∀ q₁ q₂ : C_idx, q₁ ≠ q₂ → ∀ x y : Sym, x ≠ y →
          (Finset.univ.filter fun p ↦ M p q₁ = x ∧ M p q₂ = y).card = η := by
  rw [isOrderedDesign_def]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_right' (and_congr_right' (and_congr_right' ?_))))))
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by rw [Finset.filter_congr_decidable]

/-- Every ordered design $\mathrm{OD}_\eta(s, n)$ has positive index `0 < η`. -/
theorem IsOrderedDesign.eta_pos {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : 0 < η := h.1

/-- Column count of an ordered design $\mathrm{OD}_\eta(s, n)$ equals `s`. -/
theorem IsOrderedDesign.card_col_eq {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : Fintype.card C_idx = s := h.2.1

/-- Symbol count of an ordered design $\mathrm{OD}_\eta(s, n)$ equals `n`. -/
theorem IsOrderedDesign.card_sym_eq {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : Fintype.card Sym = n := h.2.2.1

/-- Every strength-$2$ ordered design $\mathrm{OD}_\eta(s, n)$ has at least two columns. -/
theorem IsOrderedDesign.two_le_s {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : 2 ≤ s := h.2.2.2.1

/-- In an ordered design $\mathrm{OD}_\eta(s, n)$, `s ≤ n`. -/
theorem IsOrderedDesign.s_le_n {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : s ≤ n := h.2.2.2.2.1

/-- Every ordered design $\mathrm{OD}_\eta(s, n)$ has at least two symbols (`2 ≤ n`). -/
theorem IsOrderedDesign.two_le_n {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : 2 ≤ n := le_trans h.two_le_s h.s_le_n

/-- Row count of an ordered design $\mathrm{OD}_\eta(s, n)$ equals `η * (n ^ 2 - n)`. -/
theorem IsOrderedDesign.card_row_eq {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : Fintype.card R_idx = η * (n ^ 2 - n) := h.2.2.2.2.2.1

/-- Every ordered design has strictly positive row count `0 < Fintype.card R_idx`. -/
theorem IsOrderedDesign.card_row_pos {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) : 0 < Fintype.card R_idx := by
  rw [h.card_row_eq]
  have hn2 : 2 ≤ n := h.two_le_n
  have hmul : 2 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn2
  exact Nat.mul_pos h.eta_pos (by omega)

/-- Every row `M p` of an ordered design consists of distinct symbols. -/
theorem IsOrderedDesign.row_injective {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) (p : R_idx) : Function.Injective (M p) := h.2.2.2.2.2.2.1 p

/-- In an ordered design $\mathrm{OD}_\eta(n, n)$ with $s = n$, every row `M p` is bijective. -/
theorem IsOrderedDesign.row_bijective {M : R_idx → C_idx → Sym} {η n : ℕ}
    (h : IsOrderedDesign M η n n) (p : R_idx) : Function.Bijective (M p) :=
  (Fintype.bijective_iff_injective_and_card (M p)).mpr
    ⟨h.row_injective p, h.card_col_eq.trans h.card_sym_eq.symm⟩

/-- In any two distinct columns `q₁ ≠ q₂`, every ordered pair `x ≠ y` appears in `η` rows. -/
theorem IsOrderedDesign.card_filter_pair_eq [DecidableEq Sym]
    {M : R_idx → C_idx → Sym} {η s n : ℕ} (h : IsOrderedDesign M η s n)
    {q₁ q₂ : C_idx} (hq : q₁ ≠ q₂) {x y : Sym} (hxy : x ≠ y) :
    (Finset.univ.filter fun p ↦ M p q₁ = x ∧ M p q₂ = y).card = η :=
  (isOrderedDesign_iff.mp h).2.2.2.2.2.2.2 q₁ q₂ hq x y hxy

/-- In any column `q` of an ordered design $\mathrm{OD}_\eta(s, n)$, every symbol `x : Sym` appears
in `η * (n - 1)` rows. -/
theorem IsOrderedDesign.card_filter_col_eq [DecidableEq Sym]
    {M : R_idx → C_idx → Sym} {η s n : ℕ} (h : IsOrderedDesign M η s n) (q : C_idx) (x : Sym) :
    (Finset.univ.filter fun p ↦ M p q = x).card = η * (n - 1) := by
  classical
  have hC : 1 < Fintype.card C_idx := by rw [h.card_col_eq]; exact h.two_le_s
  have : Nontrivial C_idx := Fintype.one_lt_card_iff_nontrivial.mp hC
  obtain ⟨q', hq'⟩ := exists_ne q
  have hqq' : q ≠ q' := hq'.symm
  have hpart : (Finset.univ.filter fun p : R_idx ↦ M p q = x) =
      (Finset.univ.erase x).biUnion
        (fun y ↦ Finset.univ.filter fun p : R_idx ↦ M p q = x ∧ M p q' = y) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, and_true]
    exact ⟨fun hp ↦ ⟨M p q', fun heq ↦ hqq' (h.row_injective p (hp.trans heq.symm)), hp, rfl⟩,
      fun ⟨_, _, hp, _⟩ ↦ hp⟩
  rw [hpart, Finset.card_biUnion]
  · have hsum : ∑ y ∈ Finset.univ.erase x,
        (Finset.univ.filter fun p : R_idx ↦ M p q = x ∧ M p q' = y).card =
        ∑ _y ∈ Finset.univ.erase x, η :=
      Finset.sum_congr rfl fun y hy ↦
        h.card_filter_pair_eq hqq' (Finset.ne_of_mem_erase hy).symm
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      h.card_sym_eq, smul_eq_mul, mul_comm]
  · intro y₁ _ y₂ _ hy₁₂
    exact Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
      hy₁₂ ((Finset.mem_filter.mp hp₁).2.2.symm.trans (Finset.mem_filter.mp hp₂).2.2)

/-- Reindexing rows, columns, and symbols along equivalences preserves `IsOrderedDesign`. -/
theorem IsOrderedDesign.reindex {R_idx' C_idx' Sym' : Type*}
    [Fintype R_idx'] [Fintype C_idx'] [Fintype Sym'] {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) (eR : R_idx' ≃ R_idx) (eC : C_idx' ≃ C_idx) (eS : Sym ≃ Sym') :
    IsOrderedDesign (fun r c ↦ eS (M (eR r) (eC c))) η s n := by
  classical
  rw [isOrderedDesign_iff]
  refine ⟨h.eta_pos, by rw [Fintype.card_congr eC, h.card_col_eq],
    by rw [Fintype.card_congr eS.symm, h.card_sym_eq], h.two_le_s, h.s_le_n,
    by rw [Fintype.card_congr eR, h.card_row_eq],
    fun r _ _ heq ↦ eC.injective (h.row_injective (eR r) (eS.injective heq)), ?_⟩
  intro c₁ c₂ hc x y hxy
  rw [← Fintype.card_subtype, ← h.card_filter_pair_eq (fun h0 ↦ hc (eC.injective h0))
    (fun h0 ↦ hxy (eS.symm.injective h0)), ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun r ↦ ⟨eR r.1, eS.injective (by simp [r.2.1]), eS.injective (by simp [r.2.2])⟩
      invFun := fun p ↦ ⟨eR.symm p.1, by simp [p.2.1], by simp [p.2.2]⟩
      left_inv := fun r ↦ Subtype.ext (eR.symm_apply_apply r.1)
      right_inv := fun p ↦ Subtype.ext (eR.apply_symm_apply p.1) }

end Predicates

/-- Stacks `m` vertical copies of an array `M : R_idx → C_idx → Sym` over `Fin m × R_idx`. -/
def stackOrderedDesign (m : ℕ) {R_idx C_idx Sym : Type*}
    (M : R_idx → C_idx → Sym) : (Fin m × R_idx) → C_idx → Sym := fun p q ↦ M p.2 q

theorem stackOrderedDesign_def (m : ℕ) {R_idx C_idx Sym : Type*} (M : R_idx → C_idx → Sym) :
    stackOrderedDesign m M = fun p q ↦ M p.2 q := rfl

@[simp, grind =] theorem stackOrderedDesign_apply (m : ℕ) {R_idx C_idx Sym : Type*}
    (M : R_idx → C_idx → Sym) (p : Fin m × R_idx) (q : C_idx) :
    stackOrderedDesign m M p q = M p.2 q := rfl

/-- Stacking `m` copies (`0 < m`) of an $\mathrm{OD}_\eta(s, n)$ yields an
$\mathrm{OD}_{m \eta}(s, n)$. -/
theorem IsOrderedDesign.stack {R_idx C_idx Sym : Type*}
    [Fintype R_idx] [Fintype C_idx] [Fintype Sym] {M : R_idx → C_idx → Sym} {η s n : ℕ}
    (h : IsOrderedDesign M η s n) {m : ℕ} (hm : 0 < m) :
    IsOrderedDesign (stackOrderedDesign m M) (m * η) s n := by
  classical
  rw [isOrderedDesign_iff]
  refine ⟨Nat.mul_pos hm h.eta_pos, h.card_col_eq, h.card_sym_eq, h.two_le_s, h.s_le_n,
    by rw [Fintype.card_prod, Fintype.card_fin, h.card_row_eq, mul_assoc],
    fun p ↦ h.row_injective p.2, ?_⟩
  intro q₁ q₂ hq x y hxy
  rw [← Fintype.card_subtype, ← h.card_filter_pair_eq hq hxy, ← Fintype.card_subtype]
  conv_rhs => rw [← Fintype.card_fin m, ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- An array `A : R_idx → C_idx → Sym` is a strength-$2$ *orthogonal array* of size
`η * n ^ 2 × k` over an `n`-element symbol set `Sym` if `0 < η`, `2 ≤ k`, and in any two distinct
columns every ordered pair `(x, y) : Sym × Sym` appears in `η` rows. -/
def IsOrthogonalArray {R_idx C_idx Sym : Type*} [Fintype R_idx] [Fintype C_idx] [Fintype Sym]
    (A : R_idx → C_idx → Sym) (η k n : ℕ) : Prop :=
  0 < η ∧ Fintype.card C_idx = k ∧ Fintype.card Sym = n ∧ 2 ≤ k ∧
    Fintype.card R_idx = η * n ^ 2 ∧
    ∀ c₁ c₂ : C_idx, c₁ ≠ c₂ → ∀ x y : Sym,
      (by classical exact
        ((Finset.univ : Finset R_idx).filter (fun r ↦ A r c₁ = x ∧ A r c₂ = y)).card) = η

theorem isOrthogonalArray_def {R_idx C_idx Sym : Type*}
    [Fintype R_idx] [Fintype C_idx] [Fintype Sym] (A : R_idx → C_idx → Sym) (η k n : ℕ) :
    IsOrthogonalArray A η k n =
      (0 < η ∧ Fintype.card C_idx = k ∧ Fintype.card Sym = n ∧ 2 ≤ k ∧
        Fintype.card R_idx = η * n ^ 2 ∧
        ∀ c₁ c₂ : C_idx, c₁ ≠ c₂ → ∀ x y : Sym,
          (by classical exact
            ((Finset.univ : Finset R_idx).filter (fun r ↦ A r c₁ = x ∧ A r c₂ = y)).card) = η) :=
  rfl

@[simp, grind =] theorem isOrthogonalArray_iff {R_idx C_idx Sym : Type*}
    [Fintype R_idx] [Fintype C_idx] [Fintype Sym] [DecidableEq Sym]
    {A : R_idx → C_idx → Sym} {η k n : ℕ} :
    IsOrthogonalArray A η k n ↔
      0 < η ∧ Fintype.card C_idx = k ∧ Fintype.card Sym = n ∧ 2 ≤ k ∧
        Fintype.card R_idx = η * n ^ 2 ∧
        ∀ c₁ c₂ : C_idx, c₁ ≠ c₂ → ∀ x y : Sym,
          (Finset.univ.filter fun r ↦ A r c₁ = x ∧ A r c₂ = y).card = η := by
  rw [isOrthogonalArray_def]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_right' ?_))))
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ by rw [Finset.filter_congr_decidable]

/-- Reindexing rows, columns, and symbols preserves `IsOrthogonalArray`. -/
theorem IsOrthogonalArray.reindex {R_idx C_idx Sym R_idx' C_idx' Sym' : Type*}
    [Fintype R_idx] [Fintype C_idx] [Fintype Sym]
    [Fintype R_idx'] [Fintype C_idx'] [Fintype Sym']
    {A : R_idx → C_idx → Sym} {η k n : ℕ}
    (h : IsOrthogonalArray A η k n) (eR : R_idx' ≃ R_idx) (eC : C_idx' ≃ C_idx) (eS : Sym ≃ Sym') :
    IsOrthogonalArray (fun r c ↦ eS (A (eR r) (eC c))) η k n := by
  classical
  obtain ⟨hη, hC, hS, hk, hR, hpair⟩ := isOrthogonalArray_iff.mp h
  rw [isOrthogonalArray_iff]
  refine ⟨hη, by rw [Fintype.card_congr eC, hC], by rw [Fintype.card_congr eS.symm, hS], hk,
    by rw [Fintype.card_congr eR, hR], ?_⟩
  intro c₁ c₂ hc x y
  rw [← Fintype.card_subtype, ← hpair (eC c₁) (eC c₂) (fun h0 ↦ hc (eC.injective h0))
    (eS.symm x) (eS.symm y), ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun r ↦ ⟨eR r.1, eS.injective (by simp [r.2.1]), eS.injective (by simp [r.2.2])⟩
      invFun := fun p ↦ ⟨eR.symm p.1, by simp [p.2.1], by simp [p.2.2]⟩
      left_inv := fun r ↦ Subtype.ext (eR.symm_apply_apply r.1)
      right_inv := fun p ↦ Subtype.ext (eR.apply_symm_apply p.1) }

/-- Rao's construction: from an index-$1$ strength-$2$ orthogonal array of size $n^2 \times (s + 1)$
with $2 \le s \le n$, standardizing one column and deleting the $n$ constant rows produces an
ordered design $\mathrm{OD}_1(s, n)$. -/
theorem exists_isOrderedDesign_one_of_isOrthogonalArray {R_idx C_oa Sym : Type*}
    [Fintype R_idx] [Fintype C_oa] [Fintype Sym] {A : R_idx → C_oa → Sym} {s n : ℕ}
    (hOA : IsOrthogonalArray A 1 (s + 1) n) (hs2 : 2 ≤ s) (hsn : s ≤ n) :
    ∃ M : Fin (n ^ 2 - n) → Fin s → Sym, IsOrderedDesign M 1 s n := by
  classical
  obtain ⟨_, hC, hS, _, hR, hpair⟩ := isOrthogonalArray_iff.mp hOA
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C_oa)
  obtain ⟨z₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Sym)
  let C' := {c : C_oa // c ≠ c₀}
  have hcardC' : Fintype.card C' = s := by
    have heq : (Finset.univ.filter fun c : C_oa ↦ c ≠ c₀) = Finset.univ.erase c₀ := by
      ext c; simp
    rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ, hC]
    omega
  let R₀ := {r : R_idx // A r c₀ = z₀}
  let R₁ := {r : R_idx // ¬ A r c₀ = z₀}
  have hex_unique : ∀ (c₁ c₂ : C_oa), c₁ ≠ c₂ → ∀ x y : Sym,
      ∃! r : R_idx, A r c₁ = x ∧ A r c₂ = y := by
    intro c₁ c₂ hc x y
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (hpair c₁ c₂ hc x y)
    have hmem : ∀ r : R_idx, (A r c₁ = x ∧ A r c₂ = y) ↔ r = r₀ := fun r ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        Finset.ext_iff.mp hr₀ r
    exact ⟨r₀, (hmem r₀).mpr rfl, fun r hr ↦ (hmem r).mp hr⟩
  have hbij_col : ∀ c : C', Function.Bijective (fun r : R₀ ↦ A r.1 c.1) := by
    intro c; rw [Function.bijective_iff_existsUnique]; intro y
    obtain ⟨r, ⟨hr0, hrc⟩, huniq⟩ := hex_unique c₀ c.1 c.2.symm z₀ y
    exact ⟨⟨r, hr0⟩, hrc, fun r' hr' ↦ Subtype.ext (huniq r'.1 ⟨r'.2, hr'⟩)⟩
  obtain ⟨c_ref⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C')
  let e₀ : R₀ ≃ Sym := Equiv.ofBijective _ (hbij_col c_ref)
  let σ : C' → (Sym ≃ Sym) := fun c ↦ (Equiv.ofBijective _ (hbij_col c)).symm.trans e₀
  have hσ_R₀ : ∀ (r₀ : R₀) (c : C'), σ c (A r₀.1 c.1) = e₀ r₀ := fun r₀ c ↦ by
    change e₀ ((Equiv.ofBijective _ (hbij_col c)).symm
      ((Equiv.ofBijective _ (hbij_col c)) r₀)) = e₀ r₀
    simp
  have hcardR₀ : Fintype.card R₀ = n := by rw [Fintype.card_congr e₀, hS]
  have hcardR₁ : Fintype.card R₁ = 1 * (n ^ 2 - n) := by
    have hc := Fintype.card_subtype_compl (fun r : R_idx ↦ A r c₀ = z₀)
    change Fintype.card R₁ = Fintype.card R_idx - Fintype.card R₀ at hc; omega
  let M' : R₁ → C' → Sym := fun r c ↦ σ c (A r.1 c.1)
  have hOD' : IsOrderedDesign M' 1 s n := by
    rw [isOrderedDesign_iff]
    refine ⟨Nat.one_pos, hcardC', hS, hs2, hsn, hcardR₁, ?_, ?_⟩
    · intro r c₁ c₂ heq
      by_contra hc12
      have hne_oa : c₁.1 ≠ c₂.1 := fun h0 ↦ hc12 (Subtype.ext h0)
      let x := M' r c₁; let r₀ : R₀ := e₀.symm x
      obtain ⟨_, _, huniq⟩ := hex_unique c₁.1 c₂.1 hne_oa ((σ c₁).symm x) ((σ c₂).symm x)
      have hr_mem : A r.1 c₁.1 = (σ c₁).symm x ∧ A r.1 c₂.1 = (σ c₂).symm x :=
        ⟨(σ c₁).injective (by simp [M', x]), (σ c₂).injective (by simp [M', x, ← heq])⟩
      have hr0_mem : A r₀.1 c₁.1 = (σ c₁).symm x ∧ A r₀.1 c₂.1 = (σ c₂).symm x :=
        ⟨(σ c₁).injective (by simp [hσ_R₀, r₀]), (σ c₂).injective (by simp [hσ_R₀, r₀])⟩
      exact r.2 ((huniq r.1 hr_mem).trans (huniq r₀.1 hr0_mem).symm ▸ r₀.2)
    · intro c₁ c₂ hc12 x y hxy
      have hne_oa : c₁.1 ≠ c₂.1 := fun h0 ↦ hc12 (Subtype.ext h0)
      obtain ⟨r_star, hr_star, huniq⟩ :=
        hex_unique c₁.1 c₂.1 hne_oa ((σ c₁).symm x) ((σ c₂).symm y)
      have hr_not_z0 : ¬ A r_star c₀ = z₀ := fun hz0 ↦ by
        let r₀ : R₀ := ⟨r_star, hz0⟩
        have hx0 : x = e₀ r₀ := by rw [← (σ c₁).apply_symm_apply x, ← hr_star.1, hσ_R₀ r₀ c₁]
        have hy0 : y = e₀ r₀ := by rw [← (σ c₂).apply_symm_apply y, ← hr_star.2, hσ_R₀ r₀ c₂]
        exact hxy (hx0.trans hy0.symm)
      refine Finset.card_eq_one.mpr ⟨⟨r_star, hr_not_z0⟩, ?_⟩
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [M', hr_star.1],
        by simp [M', hr_star.2]⟩, fun r hr ↦ ?_⟩
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hr
      exact Subtype.ext (huniq r.1 ⟨(σ c₁).injective (by simp [M'] at h1; simp [h1]),
        (σ c₂).injective (by simp [M'] at h2; simp [h2])⟩)
  exact ⟨_, hOD'.reindex (Fintype.equivFinOfCardEq (by simpa using hcardR₁)).symm
    (Fintype.equivFinOfCardEq hcardC').symm (Equiv.refl Sym)⟩

/-- Projective-slope strength-$2$ orthogonal array of size $q^2 \times (q + 1)$ over a finite field
`F`, mapping row `(a, b)` to `a` on column `none` and `a * t + b` on column `some t`. -/
def fieldOrthogonalArray (F : Type*) [Field F] (p : F × F) : Option F → F
  | none => p.1
  | some t => p.1 * t + p.2

theorem fieldOrthogonalArray_def (F : Type*) [Field F] (p : F × F) (c : Option F) :
    fieldOrthogonalArray F p c = Option.casesOn c p.1 (fun t ↦ p.1 * t + p.2) := by
  cases c <;> rfl

@[simp, grind =] theorem fieldOrthogonalArray_apply_none (F : Type*) [Field F] (p : F × F) :
    fieldOrthogonalArray F p none = p.1 := rfl

@[simp, grind =] theorem fieldOrthogonalArray_apply_some (F : Type*) [Field F] (p : F × F) (t : F) :
    fieldOrthogonalArray F p (some t) = p.1 * t + p.2 := rfl

/-- Over any finite field `F` of cardinality `q`, `fieldOrthogonalArray F` is an orthogonal array of
size $q^2 \times (q + 1)$. -/
theorem isOrthogonalArray_fieldOrthogonalArray (F : Type*) [Field F] [Fintype F] :
    IsOrthogonalArray (fieldOrthogonalArray F) 1 (Fintype.card F + 1) (Fintype.card F) := by
  classical
  rw [isOrthogonalArray_iff]
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨Nat.one_pos, Fintype.card_option, rfl, by omega, by simp [sq], ?_⟩
  intro c₁ c₂ hc x y
  rcases c₁ with _ | t₁ <;> rcases c₂ with _ | t₂
  · exact False.elim (hc rfl)
  · refine Finset.card_eq_one.mpr ⟨(x, y - x * t₂), ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by simp⟩, fun ⟨a, b⟩ hp ↦ ?_⟩
    obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hp
    simp only [fieldOrthogonalArray_apply_none, fieldOrthogonalArray_apply_some] at ha hb
    exact Prod.ext ha (by subst ha; linear_combination hb)
  · refine Finset.card_eq_one.mpr ⟨(y, x - y * t₁), ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, rfl⟩, fun ⟨a, b⟩ hp ↦ ?_⟩
    obtain ⟨_, hb, ha⟩ := Finset.mem_filter.mp hp
    simp only [fieldOrthogonalArray_apply_none, fieldOrthogonalArray_apply_some] at ha hb
    exact Prod.ext ha (by subst ha; linear_combination hb)
  · have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr fun h0 ↦ hc (congr_arg some h0)
    let a₀ := (x - y) / (t₁ - t₂)
    refine Finset.card_eq_one.mpr ⟨(a₀, x - a₀ * t₁), ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩, fun ⟨a, b⟩ hp ↦ ?_⟩
    · simp only [fieldOrthogonalArray_apply_some]
      calc a₀ * t₂ + (x - a₀ * t₁) = x - a₀ * (t₁ - t₂) := by ring
        _ = x - (x - y) := by rw [div_mul_cancel₀ _ hsub]
        _ = y := by ring
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      simp only [fieldOrthogonalArray_apply_some] at h1 h2
      have ha : a = a₀ := (eq_div_iff hsub).mpr (by linear_combination h1 - h2)
      exact Prod.ext ha (by linear_combination h1 - congr_arg (· * t₁) ha)

/-- For every prime power `q`, there exists an orthogonal array of size $q^2 \times (q + 1)$ over
`Fin q`. -/
theorem exists_isOrthogonalArray_one_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Fin (q ^ 2) → Fin (q + 1) → Fin q, IsOrthogonalArray A 1 (q + 1) q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  have hOA := isOrthogonalArray_fieldOrthogonalArray (GaloisField p k)
  rw [hcard] at hOA
  exact ⟨_, hOA.reindex (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, hcard, sq])).symm
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, hcard])).symm
    (Fintype.equivFinOfCardEq hcard)⟩

/-- Affine-group ordered design $\mathrm{OD}_1(q, q)$ over a finite field `F` of cardinality `q`,
mapping row `(u, b) : Fˣ × F` and column `t : F` to `(u : F) * t + b`. -/
def fieldOrderedDesign (F : Type*) [Field F] (p : Fˣ × F) (t : F) : F := (p.1 : F) * t + p.2

theorem fieldOrderedDesign_def (F : Type*) [Field F] :
    fieldOrderedDesign F = fun (p : Fˣ × F) (t : F) ↦ (p.1 : F) * t + p.2 := rfl

@[simp, grind =] theorem fieldOrderedDesign_apply (F : Type*) [Field F] (p : Fˣ × F) (t : F) :
    fieldOrderedDesign F p t = (p.1 : F) * t + p.2 := rfl

/-- Over any finite field `F` with decidable equality, `fieldOrderedDesign F` is an ordered design
$\mathrm{OD}_1(|F|, |F|)$. -/
theorem isOrderedDesign_fieldOrderedDesign (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsOrderedDesign (fieldOrderedDesign F) 1 (Fintype.card F) (Fintype.card F) := by
  rw [isOrderedDesign_iff]
  refine ⟨Nat.one_pos, rfl, rfl, Fintype.one_lt_card, le_rfl,
    by rw [Fintype.card_prod, Fintype.card_units, one_mul, Nat.sub_mul, sq, one_mul],
    fun p _ _ heq ↦ mul_left_cancel₀ p.1.ne_zero (add_right_cancel heq), ?_⟩
  intro t₁ t₂ ht x y hxy
  have hsub_t : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr ht
  let a₀ : F := (x - y) / (t₁ - t₂)
  let u₀ : Fˣ := Units.mk0 a₀ (div_ne_zero (sub_ne_zero.mpr hxy) hsub_t)
  refine Finset.card_eq_one.mpr ⟨(u₀, x - a₀ * t₁), ?_⟩
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun ⟨u, b⟩ hp ↦ ?_⟩
  · change a₀ * t₁ + (x - a₀ * t₁) = x ∧ a₀ * t₂ + (x - a₀ * t₁) = y
    refine ⟨by ring, ?_⟩
    calc a₀ * t₂ + (x - a₀ * t₁) = x - a₀ * (t₁ - t₂) := by ring
      _ = x - (x - y) := by rw [div_mul_cancel₀ _ hsub_t]
      _ = y := by ring
  · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    simp only [fieldOrderedDesign_apply] at h1 h2
    have hu_val : (u : F) = a₀ := (eq_div_iff hsub_t).mpr (by linear_combination h1 - h2)
    exact Prod.ext (Units.ext hu_val) (by linear_combination h1 - congr_arg (· * t₁) hu_val)

/-- For any prime power `q`, there exists an ordered design $\mathrm{OD}_1(q, q)$ on `Fin q`. -/
theorem exists_isOrderedDesign_one_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ M : Fin (q ^ 2 - q) → Fin q → Fin q, IsOrderedDesign M 1 q q := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  have hOD := isOrderedDesign_fieldOrderedDesign (GaloisField p k)
  rw [hcard] at hOD
  have hR : Fintype.card ((GaloisField p k)ˣ × GaloisField p k) = (p ^ k) ^ 2 - p ^ k := by
    simpa using hOD.card_row_eq
  exact ⟨_, hOD.reindex (Fintype.equivFinOfCardEq hR).symm
    (Fintype.equivFinOfCardEq hcard).symm (Fintype.equivFinOfCardEq hcard)⟩

/-- Carrier-polymorphic prime-power existence: for any finite type `Sym` whose cardinality is a
prime power, there exists an ordered design $\mathrm{OD}_1(|Sym|, |Sym|)$ over `Sym`. -/
theorem exists_isOrderedDesign_one_card_of_isPrimePow {Sym : Type*} [Fintype Sym]
    (hq : IsPrimePow (Fintype.card Sym)) :
    ∃ M : Fin (Fintype.card Sym ^ 2 - Fintype.card Sym) → Sym → Sym,
      IsOrderedDesign M 1 (Fintype.card Sym) (Fintype.card Sym) := by
  obtain ⟨M₀, hM₀⟩ := exists_isOrderedDesign_one_of_isPrimePow hq
  let eS : Fin (Fintype.card Sym) ≃ Sym := (Fintype.equivFin Sym).symm
  exact ⟨_, hM₀.reindex (Equiv.refl _) eS.symm eS⟩

/-- Concrete $6 \times 3$ ordered design $\mathrm{OD}_1(3, 3)$ on `Fin 3` listing all six
permutations of `{0, 1, 2}`. -/
def example44OD : Fin 6 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2] | 1 => ![1, 2, 0] | 2 => ![2, 0, 1]
  | 3 => ![0, 2, 1] | 4 => ![1, 0, 2] | 5 => ![2, 1, 0]

theorem example44OD_def :
    example44OD = fun (p : Fin 6) ↦ match p with
      | 0 => ![0, 1, 2] | 1 => ![1, 2, 0] | 2 => ![2, 0, 1]
      | 3 => ![0, 2, 1] | 4 => ![1, 0, 2] | 5 => ![2, 1, 0] := rfl

@[simp, grind =] theorem example44OD_apply (p : Fin 6) (q : Fin 3) :
    example44OD p q = (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1],
      ![0, 2, 1], ![1, 0, 2], ![2, 1, 0]] : Fin 6 → Fin 3 → Fin 3) p q := by
  fin_cases p <;> rfl

/-- `example44OD` is a valid ordered design $\mathrm{OD}_1(3, 3)$. -/
theorem isOrderedDesign_example44OD : IsOrderedDesign example44OD 1 3 3 := by
  rw [isOrderedDesign_iff]; decide

end OrderedDesigns

/-! ### 3. Construction of $\mathrm{SBBD}^*$ and $\mathrm{SBBD}$ via Ordered Designs -/

section ConstructedSBBD

section Blocks
variable {V B R_idx C_idx : Type*}

/-- Bipartite block family on `C_idx ⊕ V` arranged from `blocks : B → Finset V` according to
`M : R_idx → C_idx → B`: in row `p : R_idx`, left vertex `q : C_idx` is adjacent to right vertex
`x : V` iff `x ∈ blocks (M p q)`. -/
def constructedBlocks (blocks : B → Finset V) (M : R_idx → C_idx → B) (p : R_idx) :
    SimpleGraph (C_idx ⊕ V) where
  Adj u w := Sum.casesOn u
    (fun q ↦ Sum.casesOn w (fun _ ↦ False) (fun x ↦ x ∈ blocks (M p q)))
    (fun x ↦ Sum.casesOn w (fun q ↦ x ∈ blocks (M p q)) (fun _ ↦ False))
  symm := ⟨fun u w h ↦ by cases u <;> cases w <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

theorem constructedBlocks_def (blocks : B → Finset V) (M : R_idx → C_idx → B) (p : R_idx) :
    constructedBlocks blocks M p =
      { Adj := fun u w ↦ Sum.casesOn u
          (fun q ↦ Sum.casesOn w (fun _ ↦ False) (fun x ↦ x ∈ blocks (M p q)))
          (fun x ↦ Sum.casesOn w (fun q ↦ x ∈ blocks (M p q)) (fun _ ↦ False))
        symm := ⟨fun u w h ↦ by cases u <;> cases w <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := rfl

@[simp, grind =] theorem constructedBlocks_adj_inl_inr (blocks : B → Finset V)
    (M : R_idx → C_idx → B) (p : R_idx) (q : C_idx) (x : V) :
    (constructedBlocks blocks M p).Adj (Sum.inl q) (Sum.inr x) ↔ x ∈ blocks (M p q) := Iff.rfl

@[simp, grind =] theorem constructedBlocks_adj_inr_inl (blocks : B → Finset V)
    (M : R_idx → C_idx → B) (p : R_idx) (x : V) (q : C_idx) :
    (constructedBlocks blocks M p).Adj (Sum.inr x) (Sum.inl q) ↔ x ∈ blocks (M p q) := Iff.rfl

@[simp] theorem constructedBlocks_adj_inl_inl (blocks : B → Finset V) (M : R_idx → C_idx → B)
    (p : R_idx) (q q' : C_idx) : ¬ (constructedBlocks blocks M p).Adj (Sum.inl q) (Sum.inl q') := id

@[simp] theorem constructedBlocks_adj_inr_inr (blocks : B → Finset V) (M : R_idx → C_idx → B)
    (p : R_idx) (x x' : V) : ¬ (constructedBlocks blocks M p).Adj (Sum.inr x) (Sum.inr x') := id

/-- Decidable adjacency instance for `constructedBlocks` when `[DecidableEq V]` is available. -/
instance instDecidableRelConstructedBlocksAdj [DecidableEq V] (blocks : B → Finset V)
    (M : R_idx → C_idx → B) (p : R_idx) : DecidableRel (constructedBlocks blocks M p).Adj :=
  fun u w ↦ by
    rcases u with q | x <;> rcases w with q' | x' <;>
      simp only [constructedBlocks_def] <;> infer_instance

/-- Every graph `constructedBlocks blocks M p` is a subgraph of
`completeBipartiteGraph C_idx V`. -/
theorem constructedBlocks_le_completeBipartiteGraph (blocks : B → Finset V)
    (M : R_idx → C_idx → B) (p : R_idx) :
    constructedBlocks blocks M p ≤ completeBipartiteGraph C_idx V :=
  le_completeBipartiteGraph_iff.mpr ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Every graph `constructedBlocks blocks M p` is a bipartite block on `C_idx ⊕ V`. -/
theorem isBipartiteBlock_constructedBlocks (blocks : B → Finset V)
    (M : R_idx → C_idx → B) (p : R_idx) : IsBipartiteBlock C_idx V (constructedBlocks blocks M p) :=
  isBipartiteBlock_iff.mpr (constructedBlocks_le_completeBipartiteGraph blocks M p)

/-- Entrywise identity $X_{p, (q, x)} = H_{M_{p, q}, x}$ connecting `designMatrix` of
`constructedBlocks blocks M` to `incidenceMatrix` of `blocks`. -/
@[simp, grind =] theorem designMatrix_constructedBlocks_apply (R : Type*) [Zero R] [One R]
    (blocks : B → Finset V) (M : R_idx → C_idx → B) (p : R_idx) (qx : C_idx × V) :
    designMatrix R (constructedBlocks blocks M) p qx =
      incidenceMatrix R blocks (M p qx.1) qx.2 := by
  by_cases hmem : qx.2 ∈ blocks (M p qx.1)
  · rw [designMatrix_apply_of_adj R _ hmem, incidenceMatrix_apply_of_mem R _ hmem]
  · rw [designMatrix_apply_of_not_adj R _ hmem, incidenceMatrix_apply_of_notMem R _ hmem]

/-- Row `p` of the `q`-th submatrix $X_q$ of `designMatrix R (constructedBlocks blocks M)` is row
$\mathbf{h}_{M_{p, q}}$ of `incidenceMatrix R blocks`. -/
@[simp, grind =] theorem designSubmatrix_constructedBlocks_row (R : Type*) [Zero R] [One R]
    (blocks : B → Finset V) (M : R_idx → C_idx → B) (q : C_idx) (p : R_idx) :
    designSubmatrix (designMatrix R (constructedBlocks blocks M)) q p =
      incidenceMatrix R blocks (M p q) := by
  ext x; rw [designSubmatrix_apply, designMatrix_constructedBlocks_apply]

end Blocks

/-- Degree of left vertex `Sum.inl q` in `constructedBlocks blocks M p` equals
`(blocks (M p q)).card`. -/
theorem degree_constructedBlocks_inl {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype C_idx] [DecidableEq V]
    (blocks : B → Finset V) (M : R_idx → C_idx → B) (p : R_idx) (q : C_idx) :
    (constructedBlocks blocks M p).degree (Sum.inl q) = (blocks (M p q)).card := by
  have hnb : (constructedBlocks blocks M p).neighborFinset (Sum.inl q) =
      (blocks (M p q)).map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (q' | x) <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map]

/-- Degree of right vertex `Sum.inr x` in `constructedBlocks blocks M p` equals the number of
columns `q : C_idx` with `x ∈ blocks (M p q)`. -/
theorem degree_constructedBlocks_inr {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype C_idx] [DecidableEq V]
    (blocks : B → Finset V) (M : R_idx → C_idx → B) (p : R_idx) (x : V) :
    (constructedBlocks blocks M p).degree (Sum.inr x) =
      (Finset.univ.filter fun q : C_idx ↦ x ∈ blocks (M p q)).card := by
  have hnb : (constructedBlocks blocks M p).neighborFinset (Sum.inr x) =
      (Finset.univ.filter fun q : C_idx ↦ x ∈ blocks (M p q)).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by ext (q | x') <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map]

/-- Parameter quadruple $\Lambda = (\eta r (b - 1), \eta \lambda (b - 1), \eta r (r - 1),
\eta (r^2 - \lambda))$ for the ordered-design SBBD construction. -/
def constructedParams (η b r lam : ℕ) : SBBDParams :=
  ⟨η * r * (b - 1), η * lam * (b - 1), η * r * (r - 1), η * (r ^ 2 - lam)⟩

theorem constructedParams_def (η b r lam : ℕ) :
    constructedParams η b r lam =
      ⟨η * r * (b - 1), η * lam * (b - 1), η * r * (r - 1), η * (r ^ 2 - lam)⟩ := rfl

@[simp, grind =] theorem constructedParams_mu (η b r lam : ℕ) :
    (constructedParams η b r lam).mu = η * r * (b - 1) := rfl

@[simp, grind =] theorem constructedParams_lam12 (η b r lam : ℕ) :
    (constructedParams η b r lam).lam12 = η * lam * (b - 1) := rfl

@[simp, grind =] theorem constructedParams_lam21 (η b r lam : ℕ) :
    (constructedParams η b r lam).lam21 = η * r * (r - 1) := rfl

@[simp, grind =] theorem constructedParams_lam22 (η b r lam : ℕ) :
    (constructedParams η b r lam).lam22 = η * (r ^ 2 - lam) := rfl

section MainTheorems
variable {V B R_idx C_idx : Type*} [Fintype B] [Fintype R_idx] [Fintype C_idx]

/-- When `M` is an $\mathrm{OD}_\eta(b, b)$ ($s = b$), every right vertex `Sum.inr x` has degree
`r` in every block `constructedBlocks blocks M p`. -/
theorem IsRLambdaDesign.degree_constructedBlocks_inr_of_eq [Fintype V] [DecidableEq V]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {r lam η b : ℕ}
    (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η b b) (p : R_idx) (x : V) :
    (constructedBlocks blocks M p).degree (Sum.inr x) = r := by
  rw [degree_constructedBlocks_inr, ← Fintype.card_subtype, ← hD.card_filter_mem_eq x,
    ← Fintype.card_subtype]
  let e : C_idx ≃ B := Equiv.ofBijective (M p) (hM.row_bijective p)
  exact Fintype.card_congr
    { toFun := fun q ↦ ⟨e q.1, q.2⟩
      invFun := fun i ↦ ⟨e.symm i.1, by change x ∈ blocks (e (e.symm i.1)); simpa using i.2⟩
      left_inv := fun q ↦ Subtype.ext (e.symm_apply_apply q.1)
      right_inv := fun i ↦ Subtype.ext (e.apply_symm_apply i.1) }

/-- Diagonal submatrix Gram identity $X_q^T X_q = \eta(b - 1)(r I_V + \lambda(J_V - I_V))$ for
`constructedBlocks blocks M`. -/
theorem constructedBlocks_submatrix_gram_self [DecidableEq V]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {r lam η s b : ℕ}
    (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b) (q : C_idx) :
    (designSubmatrix (designMatrix ℝ (constructedBlocks blocks M)) q)ᵀ *
        designSubmatrix (designMatrix ℝ (constructedBlocks blocks M)) q =
      ((η * (b - 1) : ℕ) : ℝ) • completelySymmetricMatrix V (r : ℝ) (lam : ℝ) := by
  classical
  rw [← sum_row_vecMulVec_eq_transpose_mul]; simp_rw [designSubmatrix_constructedBlocks_row]
  let f : B → Matrix V V ℝ := fun i ↦
    Matrix.vecMulVec (incidenceMatrix ℝ blocks i) (incidenceMatrix ℝ blocks i)
  change ∑ p : R_idx, f (M p q) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ M p q) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ i : B, (∑ p ∈ Finset.univ.filter (fun p : R_idx ↦ M p q = i), f (M p q)) =
      ((η * (b - 1) : ℕ) : ℝ) • f i := fun i ↦ by
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p : R_idx ↦ M p q = i), f (M p q) =
        ∑ _p ∈ Finset.univ.filter (fun p : R_idx ↦ M p q = i), f i :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, hM.card_filter_col_eq q i, ← Nat.cast_smul_eq_nsmul ℝ]
  simp_rw [hfib, ← Finset.smul_sum]; rw [hD.sum_row_vecMulVec_self ℝ]

/-- Off-diagonal submatrix Gram identity $X_{q_1}^T X_{q_2} =
\eta(r^2 J_V - (r I_V + \lambda(J_V - I_V)))$ for distinct columns `q₁ ≠ q₂` in
`constructedBlocks blocks M`. -/
theorem constructedBlocks_submatrix_gram_ne_eq [DecidableEq V]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {r lam η s b : ℕ}
    (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b)
    {q₁ q₂ : C_idx} (hq : q₁ ≠ q₂) :
    (designSubmatrix (designMatrix ℝ (constructedBlocks blocks M)) q₁)ᵀ *
        designSubmatrix (designMatrix ℝ (constructedBlocks blocks M)) q₂ =
      (η : ℝ) • (((r : ℝ) ^ 2) • allOnesMatrix V ℝ -
        completelySymmetricMatrix V (r : ℝ) (lam : ℝ)) := by
  classical
  rw [← sum_row_vecMulVec_eq_transpose_mul]; simp_rw [designSubmatrix_constructedBlocks_row]
  let g : B × B → Matrix V V ℝ := fun ij ↦
    Matrix.vecMulVec (incidenceMatrix ℝ blocks ij.1) (incidenceMatrix ℝ blocks ij.2)
  change ∑ p : R_idx, g (M p q₁, M p q₂) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ (M p q₁, M p q₂))
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ ij : B × B,
      (∑ p ∈ Finset.univ.filter (fun p : R_idx ↦ (M p q₁, M p q₂) = ij), g (M p q₁, M p q₂)) =
        ((Finset.univ.filter fun p : R_idx ↦ M p q₁ = ij.1 ∧ M p q₂ = ij.2).card : ℝ) • g ij := by
    intro ⟨i, j⟩
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p : R_idx ↦ (M p q₁, M p q₂) = (i, j)),
        g (M p q₁, M p q₂) =
        ∑ _p ∈ Finset.univ.filter (fun p : R_idx ↦ M p q₁ = i ∧ M p q₂ = j), g (i, j) := by
      refine Finset.sum_congr (by ext p; simp [Prod.ext_iff]) fun p hp ↦ ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2; rw [h1, h2]
    rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  simp_rw [hfib]; change ∑ ij : B × B, _ = _; rw [Fintype.sum_prod_type]
  have hinner : ∀ i : B,
      (∑ j : B, ((Finset.univ.filter fun p : R_idx ↦ M p q₁ = i ∧ M p q₂ = j).card : ℝ) •
          g (i, j)) = (η : ℝ) • ((∑ j : B, g (i, j)) - g (i, i)) := fun i ↦ by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hdiag0 : (Finset.univ.filter fun p : R_idx ↦ M p q₁ = i ∧ M p q₂ = i) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      exact fun h1 h2 ↦ hq (hM.row_injective p (h1.trans h2.symm))
    have herase : ∑ j ∈ Finset.univ.erase i,
        ((Finset.univ.filter fun p : R_idx ↦ M p q₁ = i ∧ M p q₂ = j).card : ℝ) • g (i, j) =
        ∑ j ∈ Finset.univ.erase i, (η : ℝ) • g (i, j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hM.card_filter_pair_eq hq (Finset.ne_of_mem_erase hj).symm]
    rw [hdiag0, Finset.card_empty, Nat.cast_zero, zero_smul, add_zero, herase, ← Finset.smul_sum,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  simp_rw [hinner, ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [hD.sum_row_vecMulVec_all ℝ, hD.sum_row_vecMulVec_self ℝ]

/-- The design matrix of `constructedBlocks blocks M` satisfies `HasMatrixGramConditions` with
`constructedParams η b r lam`. -/
theorem hasMatrixGramConditions_constructedBlocks {blocks : B → Finset V} {M : R_idx → C_idx → B}
    {r lam η s b : ℕ} (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b) :
    HasMatrixGramConditions (designMatrix ℝ (constructedBlocks blocks M))
      (constructedParams η b r lam) := by
  classical
  rw [hasMatrixGramConditions_iff]
  refine ⟨fun q x ↦ ?_, fun q x y hxy ↦ ?_, fun q₁ q₂ hq x ↦ ?_, fun q₁ q₂ hq x y hxy ↦ ?_⟩
  · rw [constructedBlocks_submatrix_gram_self hD hM q, Matrix.smul_apply,
      completelySymmetricMatrix_apply_diag, smul_eq_mul, constructedParams_mu]; push_cast; ring
  · rw [constructedBlocks_submatrix_gram_self hD hM q, Matrix.smul_apply,
      completelySymmetricMatrix_apply_offDiag V _ _ hxy, smul_eq_mul, constructedParams_lam12]
    push_cast; ring
  · rw [constructedBlocks_submatrix_gram_ne_eq hD hM hq, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.smul_apply, allOnesMatrix_apply, completelySymmetricMatrix_apply_diag, smul_eq_mul,
      smul_eq_mul, mul_one, constructedParams_lam21]
    rcases r with _ | r <;> push_cast <;> ring
  · rw [constructedBlocks_submatrix_gram_ne_eq hD hM hq, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.smul_apply, allOnesMatrix_apply, completelySymmetricMatrix_apply_offDiag V _ _ hxy,
      smul_eq_mul, smul_eq_mul, mul_one, constructedParams_lam22]
    have : Nontrivial V := ⟨x, y, hxy⟩
    have hlam : lam ≤ r ^ 2 := hD.lam_le_r_sq
    rw [Nat.cast_mul, Nat.cast_sub hlam, Nat.cast_pow]

/-- Main $\mathrm{SBBD}^*$ construction: arranging the blocks of an $(r, \lambda)$-design on `V`
with `b` blocks according to an ordered design $\mathrm{OD}_\eta(s, b)$ yields an `IsSBBDStar`
family with parameter quadruple `constructedParams η b r lam`. -/
theorem isSBBDStar_constructedBlocks {blocks : B → Finset V} {M : R_idx → C_idx → B}
    {r lam η s b : ℕ} (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b) :
    IsSBBDStar (constructedBlocks blocks M) (constructedParams η b r lam) :=
  (hasMatrixGramConditions_designMatrix_iff
    (constructedBlocks_le_completeBipartiteGraph blocks M)).mp
    (hasMatrixGramConditions_constructedBlocks hD hM)

/-- Parameterized $\mathrm{SBBD}^*(s, v, \eta(b^2 - b) ; \Lambda)$ theorem for
`constructedBlocks blocks M`. -/
theorem isSBBDStarWithParams_constructedBlocks [Fintype V]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {r lam η s v b : ℕ}
    (hD : IsRLambdaDesign blocks r lam) (hv : Fintype.card V = v)
    (hM : IsOrderedDesign M η s b) :
    IsSBBDStarWithParams (constructedBlocks blocks M) s v (η * (b ^ 2 - b))
      (constructedParams η b r lam) :=
  isSBBDStarWithParams_iff.mpr
    ⟨hM.card_col_eq, hv, hM.card_row_eq, isSBBDStar_constructedBlocks hD hM⟩

/-- Matrix-level $\mathrm{SBBD}^*$ theorem for `designMatrix ℝ (constructedBlocks blocks M)`. -/
theorem isMatrixSBBDStar_constructedBlocks {blocks : B → Finset V} {M : R_idx → C_idx → B}
    {r lam η s b : ℕ} (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b) :
    IsMatrixSBBDStar (designMatrix ℝ (constructedBlocks blocks M))
      (constructedParams η b r lam) :=
  isMatrixSBBDStar_iff_matrixConditions.mpr
    ⟨isZeroOneMatrix_designMatrix ℝ _, hasMatrixGramConditions_constructedBlocks hD hM⟩

/-- When `s = b`, every entry of $\sum_{q \in C_{\mathrm{idx}}} X_q$ equals `(r : ℝ)`. -/
theorem sum_designSubmatrix_constructedBlocks_eq_r {blocks : B → Finset V} {M : R_idx → C_idx → B}
    {r lam η b : ℕ} (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η b b)
    (p : R_idx) (x : V) :
    (∑ q : C_idx, designSubmatrix (designMatrix ℝ (constructedBlocks blocks M)) q) p x =
      (r : ℝ) := by
  rw [Matrix.sum_apply]; simp_rw [designSubmatrix_apply, designMatrix_constructedBlocks_apply]
  let e : C_idx ≃ B := Equiv.ofBijective (M p) (hM.row_bijective p)
  change ∑ q : C_idx, incidenceMatrix ℝ blocks (e q) x = (r : ℝ)
  rw [Equiv.sum_comp e fun i ↦ incidenceMatrix ℝ blocks i x]
  exact hD.sum_col_incidenceMatrix ℝ x

/-- When `b - r < s`, every entry of $\sum_{q \in C_{\mathrm{idx}}} X_q$ is at least `1`. -/
theorem one_le_sum_designSubmatrix_constructedBlocks {blocks : B → Finset V} {M : R_idx → C_idx → B}
    {r lam η s b : ℕ} (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b)
    (hs : b - r < s) (p : R_idx) (x : V) :
    (1 : ℝ) ≤
      (∑ q : C_idx, designSubmatrix (designMatrix ℝ (constructedBlocks blocks M)) q) p x := by
  classical
  have : Nonempty V := ⟨x⟩
  have hrb : r ≤ b := hM.card_sym_eq ▸ hD.r_le_card_blocks
  let S₁ : Finset B := Finset.univ.image (M p)
  let S₂ : Finset B := Finset.univ.filter (fun i : B ↦ x ∈ blocks i)
  have hS₁ : S₁.card = s := by
    rw [Finset.card_image_of_injective _ (hM.row_injective p), Finset.card_univ, hM.card_col_eq]
  have hS₂ : S₂.card = r := hD.card_filter_mem_eq x
  have hunion : (S₁ ∪ S₂).card ≤ b := by
    simpa [hM.card_sym_eq] using Finset.card_le_univ (S₁ ∪ S₂)
  have hinter_eq := Finset.card_union_add_card_inter S₁ S₂
  have hinter_pos : 1 ≤ (S₁ ∩ S₂).card := by omega
  have hbij : (S₁ ∩ S₂).card = (Finset.univ.filter fun q : C_idx ↦ x ∈ blocks (M p q)).card := by
    rw [← Finset.card_image_of_injective _ (hM.row_injective p)]
    congr 1; ext i
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      S₁, S₂]
    exact ⟨fun ⟨⟨q, hq⟩, hx⟩ ↦ ⟨q, hq.symm ▸ hx, hq⟩, fun ⟨q, hx, hq⟩ ↦ ⟨⟨q, hq⟩, hq ▸ hx⟩⟩
  rw [hbij] at hinter_pos
  have hsum_eq :
      (∑ q : C_idx, designSubmatrix (designMatrix ℝ (constructedBlocks blocks M)) q) p x =
        ((Finset.univ.filter fun q : C_idx ↦ x ∈ blocks (M p q)).card : ℝ) := by
    rw [Matrix.sum_apply]
    simp_rw [designSubmatrix_apply, designMatrix_constructedBlocks_apply, incidenceMatrix_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  rw [hsum_eq]; exact_mod_cast hinter_pos

/-- Spanning block criterion: when `b - r < s`, every block `constructedBlocks blocks M p` is a
spanning bipartite block on `C_idx ⊕ V`. -/
theorem isSpanningBipartiteBlock_constructedBlocks {blocks : B → Finset V} {M : R_idx → C_idx → B}
    {r lam η s b : ℕ} (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b)
    (hs : b - r < s) (p : R_idx) :
    IsSpanningBipartiteBlock C_idx V (constructedBlocks blocks M p) := by
  rw [isSpanningBipartiteBlock_iff]
  refine ⟨constructedBlocks_le_completeBipartiteGraph blocks M p, fun q ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hD.block_nonempty (M p q); exact ⟨x, hx⟩
  · have hge := one_le_sum_designSubmatrix_constructedBlocks hD hM hs p x
    rw [Matrix.sum_apply] at hge; simp_rw [designSubmatrix_apply] at hge
    by_contra! hall
    have hzero : ∑ q : C_idx, designMatrix ℝ (constructedBlocks blocks M) p (q, x) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ designMatrix_apply_of_not_adj ℝ _ (hall q)
    linarith

/-- When `b - r < s`, `constructedBlocks blocks M` is a spanning bipartite block design (`IsSBBD`)
with parameter quadruple `constructedParams η b r lam`. -/
theorem isSBBD_constructedBlocks {blocks : B → Finset V} {M : R_idx → C_idx → B} {r lam η s b : ℕ}
    (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b) (hs : b - r < s) :
    IsSBBD (constructedBlocks blocks M) (constructedParams η b r lam) :=
  isSBBD_iff.mpr ⟨isSpanningBipartiteBlock_constructedBlocks hD hM hs,
    isSBBDStar_constructedBlocks hD hM⟩

/-- Parameterized $\mathrm{SBBD}(s, v, \eta(b^2 - b) ; \Lambda)$ construction under `b - r < s`. -/
theorem isSBBDWithParams_constructedBlocks [Fintype V]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {r lam η s v b : ℕ}
    (hD : IsRLambdaDesign blocks r lam) (hv : Fintype.card V = v)
    (hM : IsOrderedDesign M η s b) (hs : b - r < s) :
    IsSBBDWithParams (constructedBlocks blocks M) s v (η * (b ^ 2 - b))
      (constructedParams η b r lam) :=
  isSBBDWithParams_iff.mpr
    ⟨hM.card_col_eq, hv, hM.card_row_eq, isSBBD_constructedBlocks hD hM hs⟩

/-- Matrix-level SBBD construction theorem under `b - r < s`. -/
theorem isMatrixSBBD_constructedBlocks {blocks : B → Finset V} {M : R_idx → C_idx → B}
    {r lam η s b : ℕ} (hD : IsRLambdaDesign blocks r lam) (hM : IsOrderedDesign M η s b)
    (hs : b - r < s) :
    IsMatrixSBBD (designMatrix ℝ (constructedBlocks blocks M))
      (constructedParams η b r lam) := by
  rw [isMatrixSBBD_iff_spanning_and_star]
  exact ⟨(hasMatrixSpanningCondition_designMatrix_iff
    (constructedBlocks_le_completeBipartiteGraph blocks M)).mpr
      (isSpanningBipartiteBlock_constructedBlocks hD hM hs),
    isMatrixSBBDStar_constructedBlocks hD hM⟩

end MainTheorems
end ConstructedSBBD

/-! ### 4. Column-Block Permutations and Multi-Permutation Stacked Designs -/

section PermutedAndStackedDesigns

/-- The $(0, 1)$-permutation matrix $P_\sigma \in R^{V_2 \times V_2}$ associated to
`σ : Equiv.Perm V₂`, with entry `1` at `(j₁, j₂)` iff `σ j₁ = j₂`. -/
def permMatrix (R : Type*) [Zero R] [One R] {V₂ : Type*} [DecidableEq V₂]
    (σ : Equiv.Perm V₂) : Matrix V₂ V₂ R :=
  Matrix.of fun j₁ j₂ ↦ if σ j₁ = j₂ then 1 else 0

theorem permMatrix_def (R : Type*) [Zero R] [One R] {V₂ : Type*} [DecidableEq V₂]
    (σ : Equiv.Perm V₂) : permMatrix R σ = Matrix.of fun j₁ j₂ ↦ if σ j₁ = j₂ then 1 else 0 := rfl

theorem permMatrix_apply (R : Type*) [Zero R] [One R] {V₂ : Type*} [DecidableEq V₂]
    (σ : Equiv.Perm V₂) (j₁ j₂ : V₂) :
    permMatrix R σ j₁ j₂ = if σ j₁ = j₂ then 1 else 0 := rfl

@[simp, grind =] theorem permMatrix_apply_of_eq (R : Type*) [Zero R] [One R] {V₂ : Type*}
    [DecidableEq V₂] (σ : Equiv.Perm V₂) {j₁ j₂ : V₂} (h : σ j₁ = j₂) :
    permMatrix R σ j₁ j₂ = 1 := by simp [permMatrix_apply, h]

@[simp, grind =] theorem permMatrix_apply_of_ne (R : Type*) [Zero R] [One R] {V₂ : Type*}
    [DecidableEq V₂] (σ : Equiv.Perm V₂) {j₁ j₂ : V₂} (h : σ j₁ ≠ j₂) :
    permMatrix R σ j₁ j₂ = 0 := by simp [permMatrix_apply, h]

/-- Every `permMatrix` is a $(0, 1)$-matrix. -/
theorem isZeroOneMatrix_permMatrix (R : Type*) [Zero R] [One R] {V₂ : Type*} [DecidableEq V₂]
    (σ : Equiv.Perm V₂) : IsZeroOneMatrix (permMatrix R σ) := by
  rw [isZeroOneMatrix_iff]; intro j₁ j₂; rw [permMatrix_apply]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Right-multiplying any matrix `A : Matrix ι V₂ R` by `permMatrix R σ` permutes columns via
`σ.symm`. -/
@[simp, grind =] theorem mul_permMatrix_apply {ι V₂ R : Type*} [Fintype V₂] [DecidableEq V₂]
    [Semiring R] (A : Matrix ι V₂ R) (σ : Equiv.Perm V₂) (k : ι) (j : V₂) :
    (A * permMatrix R σ) k j = A k (σ.symm j) := by
  rw [Matrix.mul_apply]
  have hsum : ∑ u : V₂, A k u * permMatrix R σ u j =
      ∑ u : V₂, if u = σ.symm j then A k u else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [permMatrix_apply]
      by_cases hu : u = σ.symm j
      · subst hu; simp
      · have hne : σ u ≠ j := fun h0 ↦ hu (σ.injective (by simp [h0]))
        simp [hu, hne]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (σ.symm j)]; simp

/-- Conjugating any completely symmetric matrix $a I_{V_2} + b(J_{V_2} - I_{V_2})$ by
`permMatrix R σ` leaves it unchanged: $P_\sigma^T C P_\sigma = C$. -/
@[simp, grind =] theorem transpose_permMatrix_mul_completelySymmetricMatrix_mul_permMatrix
    {V₂ R : Type*} [Fintype V₂] [DecidableEq V₂] [Ring R] (σ : Equiv.Perm V₂) (a b : R) :
    (permMatrix R σ)ᵀ * completelySymmetricMatrix V₂ a b * permMatrix R σ =
      completelySymmetricMatrix V₂ a b := by
  ext j₁ j₂; rw [mul_permMatrix_apply, Matrix.mul_apply]
  have hsum : ∑ u : V₂, (permMatrix R σ)ᵀ j₁ u *
        completelySymmetricMatrix V₂ a b u (σ.symm j₂) =
      ∑ u : V₂, if u = σ.symm j₁ then completelySymmetricMatrix V₂ a b u (σ.symm j₂) else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [Matrix.transpose_apply, permMatrix_apply]
      by_cases hu : u = σ.symm j₁
      · subst hu; simp
      · have hne : σ u ≠ j₁ := fun h0 ↦ hu (σ.injective (by simp [h0]))
        simp [hu, hne]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (σ.symm j₁)]
  simp only [Finset.mem_univ, ↓reduceIte, completelySymmetricMatrix_apply, σ.symm.injective.eq_iff]

/-- Design matrix $X^{(P)} = (X_1 P \mid \cdots \mid X_s P)$ obtained by right-multiplying each
partitioned submatrix $X_i$ of `X` by the permutation `σ : Equiv.Perm V₂`. -/
def permutedDesignMatrix {V₁ V₂ ι R : Type*} (X : Matrix ι (V₁ × V₂) R)
    (σ : Equiv.Perm V₂) : Matrix ι (V₁ × V₂) R :=
  Matrix.of fun k p ↦ X k (p.1, σ.symm p.2)

theorem permutedDesignMatrix_def {V₁ V₂ ι R : Type*} (X : Matrix ι (V₁ × V₂) R)
    (σ : Equiv.Perm V₂) :
    permutedDesignMatrix X σ = Matrix.of fun k p ↦ X k (p.1, σ.symm p.2) := rfl

@[simp, grind =] theorem permutedDesignMatrix_apply {V₁ V₂ ι R : Type*} (X : Matrix ι (V₁ × V₂) R)
    (σ : Equiv.Perm V₂) (k : ι) (p : V₁ × V₂) :
    permutedDesignMatrix X σ k p = X k (p.1, σ.symm p.2) := rfl

/-- Partitioned submatrix identity $(X^{(P)})_i = X_i P_\sigma$. -/
@[simp, grind =] theorem designSubmatrix_permutedDesignMatrix {V₁ V₂ ι R : Type*}
    [Fintype V₂] [DecidableEq V₂] [Semiring R]
    (X : Matrix ι (V₁ × V₂) R) (σ : Equiv.Perm V₂) (i : V₁) :
    designSubmatrix (permutedDesignMatrix X σ) i = designSubmatrix X i * permMatrix R σ := by
  ext k j; simp

/-- Permuting columns preserves the $(0, 1)$-matrix property. -/
theorem isZeroOneMatrix_permutedDesignMatrix {V₁ V₂ ι R : Type*} [Zero R] [One R]
    {X : Matrix ι (V₁ × V₂) R} (hX : IsZeroOneMatrix X) (σ : Equiv.Perm V₂) :
    IsZeroOneMatrix (permutedDesignMatrix X σ) := by
  rw [isZeroOneMatrix_iff] at hX ⊢; exact fun k p ↦ hX k (p.1, σ.symm p.2)

/-- Under `IsMatrixSBBDStar X Λ`, $(X_{i_1} P_\sigma)^T (X_{i_2} P_\sigma) = X_{i_1}^T X_{i_2}$
for every pair of left indices `i₁, i₂ : V₁`. -/
theorem IsMatrixSBBDStar.submatrix_mul_permMatrix_gram_eq {V₁ V₂ ι : Type*}
    [Fintype V₂] [Fintype ι] [DecidableEq V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) (σ : Equiv.Perm V₂) (i₁ i₂ : V₁) :
    (designSubmatrix X i₁ * permMatrix ℝ σ)ᵀ * (designSubmatrix X i₂ * permMatrix ℝ σ) =
      (designSubmatrix X i₁)ᵀ * designSubmatrix X i₂ := by
  have hassoc :
      (designSubmatrix X i₁ * permMatrix ℝ σ)ᵀ * (designSubmatrix X i₂ * permMatrix ℝ σ) =
        (permMatrix ℝ σ)ᵀ * ((designSubmatrix X i₁)ᵀ * designSubmatrix X i₂) * permMatrix ℝ σ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hassoc]
  by_cases hii' : i₁ = i₂
  · subst hii'
    rw [h.designSubmatrix_gram_self i₁,
      transpose_permMatrix_mul_completelySymmetricMatrix_mul_permMatrix]
  · rw [h.designSubmatrix_gram_ne hii',
      transpose_permMatrix_mul_completelySymmetricMatrix_mul_permMatrix]

/-- Information matrix invariance $(X^{(P)})^T X^{(P)} = X^T X$ for any `IsMatrixSBBDStar X Λ`. -/
theorem IsMatrixSBBDStar.gram_permutedDesignMatrix_eq {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) (σ : Equiv.Perm V₂) :
    (permutedDesignMatrix X σ)ᵀ * permutedDesignMatrix X σ = Xᵀ * X := by
  classical
  have hgram := (isMatrixSBBDStar_iff_gram_eq.mp h).2
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hshift : ((permutedDesignMatrix X σ)ᵀ * permutedDesignMatrix X σ) (i₁, j₁) (i₂, j₂) =
      (Xᵀ * X) (i₁, σ.symm j₁) (i₂, σ.symm j₂) := by simp [Matrix.mul_apply]
  rw [hshift, hgram]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi hj; simp
  · subst hi; simp [hj, σ.symm.injective.ne hj]
  · subst hj; simp [hi]
  · simp [hi, hj, σ.symm.injective.ne hj]

/-- If `X` is an `IsMatrixSBBDStar` with parameters `Λ`, so is `permutedDesignMatrix X σ`. -/
theorem IsMatrixSBBDStar.of_permutedDesignMatrix {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) (σ : Equiv.Perm V₂) :
    IsMatrixSBBDStar (permutedDesignMatrix X σ) Λ := by
  classical
  rw [isMatrixSBBDStar_iff_gram_eq]
  exact ⟨isZeroOneMatrix_permutedDesignMatrix h.1 σ,
    (h.gram_permutedDesignMatrix_eq σ).trans (isMatrixSBBDStar_iff_gram_eq.mp h).2⟩

/-- Right-permuting every submatrix $X_i$ by `σ` preserves `HasMatrixSpanningCondition`. -/
theorem HasMatrixSpanningCondition.of_permutedDesignMatrix {V₁ V₂ ι : Type*} [Fintype V₁]
    {X : Matrix ι (V₁ × V₂) ℝ} (h : HasMatrixSpanningCondition X) (σ : Equiv.Perm V₂) :
    HasMatrixSpanningCondition (permutedDesignMatrix X σ) := by
  obtain ⟨hrow, hcol⟩ := hasMatrixSpanningCondition_iff.mp h
  rw [hasMatrixSpanningCondition_iff]
  refine ⟨fun i k hzero ↦ hrow i k ?_, fun k j ↦ ?_⟩
  · ext j; simpa using congr_fun hzero (σ j)
  · simpa [Matrix.sum_apply] using hcol k (σ.symm j)

/-- If `X` is an SBBD design matrix with parameters `Λ`, then
$X^{(P)} = (X_1 P \mid \cdots \mid X_s P)$ is also an SBBD design matrix with the same parameters
`Λ`. -/
theorem IsMatrixSBBD.of_permutedDesignMatrix {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBD X Λ) (σ : Equiv.Perm V₂) :
    IsMatrixSBBD (permutedDesignMatrix X σ) Λ := by
  have hstar := h.isMatrixSBBDStar.of_permutedDesignMatrix σ
  rw [isMatrixSBBD_iff]
  refine ⟨hstar.1, isSBBD_iff.mpr ⟨fun k ↦ ?_, (isMatrixSBBDStar_iff.mp hstar).2⟩⟩
  have hspan_k := (isSBBD_iff.mp (isMatrixSBBD_iff.mp h).2).1 k
  rw [isSpanningBipartiteBlock_iff] at hspan_k ⊢
  refine ⟨blocksOfMatrix_le_completeBipartiteGraph _ k, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hspan_k.2.1 i
    exact ⟨σ j₀, by
      rw [blocksOfMatrix_adj_inl_inr, permutedDesignMatrix_apply, σ.symm_apply_apply]
      exact (blocksOfMatrix_adj_inl_inr X k i j₀).mp hj₀⟩
  · obtain ⟨i₀, hi₀⟩ := hspan_k.2.2 (σ.symm j)
    exact ⟨i₀, by
      rw [blocksOfMatrix_adj_inl_inr, permutedDesignMatrix_apply]
      exact (blocksOfMatrix_adj_inl_inr X k i₀ (σ.symm j)).mp hi₀⟩

/-- Stacked multi-permutation design matrix $X^{(P_0, \ldots, P_{u - 1})}$ with row index
`Fin u × ι`, stacking `permutedDesignMatrix X (perms t)` across `t : Fin u`. -/
def stackedPermutedDesignMatrix {V₁ V₂ ι R : Type*} {u : ℕ}
    (X : Matrix ι (V₁ × V₂) R) (perms : Fin u → Equiv.Perm V₂) :
    Matrix (Fin u × ι) (V₁ × V₂) R :=
  Matrix.of fun tk p ↦ permutedDesignMatrix X (perms tk.1) tk.2 p

theorem stackedPermutedDesignMatrix_def {V₁ V₂ ι R : Type*} {u : ℕ}
    (X : Matrix ι (V₁ × V₂) R) (perms : Fin u → Equiv.Perm V₂) :
    stackedPermutedDesignMatrix X perms =
      Matrix.of fun tk p ↦ permutedDesignMatrix X (perms tk.1) tk.2 p := rfl

@[simp, grind =] theorem stackedPermutedDesignMatrix_apply {V₁ V₂ ι R : Type*} {u : ℕ}
    (X : Matrix ι (V₁ × V₂) R) (perms : Fin u → Equiv.Perm V₂)
    (tk : Fin u × ι) (p : V₁ × V₂) :
    stackedPermutedDesignMatrix X perms tk p = permutedDesignMatrix X (perms tk.1) tk.2 p := rfl

/-- `stackedPermutedDesignMatrix` preserves the $(0, 1)$-matrix property. -/
theorem isZeroOneMatrix_stackedPermutedDesignMatrix {V₁ V₂ ι R : Type*} [Zero R] [One R] {u : ℕ}
    {X : Matrix ι (V₁ × V₂) R} (hX : IsZeroOneMatrix X) (perms : Fin u → Equiv.Perm V₂) :
    IsZeroOneMatrix (stackedPermutedDesignMatrix X perms) := by
  rw [isZeroOneMatrix_iff]
  exact fun tk p ↦ (isZeroOneMatrix_iff.mp (isZeroOneMatrix_permutedDesignMatrix hX (perms tk.1)))
    tk.2 p

/-- Information matrix of `stackedPermutedDesignMatrix X perms` equals `(u : ℝ) • (Xᵀ * X)` for any
`IsMatrixSBBDStar X Λ`. -/
theorem IsMatrixSBBDStar.gram_stackedPermutedDesignMatrix_eq {V₁ V₂ ι : Type*} [Fintype ι]
    {u : ℕ} {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) (perms : Fin u → Equiv.Perm V₂) :
    (stackedPermutedDesignMatrix X perms)ᵀ * stackedPermutedDesignMatrix X perms =
      (u : ℝ) • (Xᵀ * X) := by
  ext p q; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ t : Fin u,
      (∑ k : ι, (stackedPermutedDesignMatrix X perms)ᵀ p (t, k) *
          stackedPermutedDesignMatrix X perms (t, k) q) = (Xᵀ * X) p q := fun t ↦ by
    change ((permutedDesignMatrix X (perms t))ᵀ * permutedDesignMatrix X (perms t)) p q = _
    rw [h.gram_permutedDesignMatrix_eq (perms t)]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.smul_apply, smul_eq_mul]

/-- Stacking `u` permuted copies of an `IsMatrixSBBDStar X Λ` yields an `IsMatrixSBBDStar` with
scaled parameters `⟨u * Λ.mu, u * Λ.lam12, u * Λ.lam21, u * Λ.lam22⟩`. -/
theorem IsMatrixSBBDStar.of_stackedPermutedDesignMatrix {V₁ V₂ ι : Type*} [Fintype ι]
    {u : ℕ} {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) (perms : Fin u → Equiv.Perm V₂) :
    IsMatrixSBBDStar (stackedPermutedDesignMatrix X perms)
      ⟨u * Λ.mu, u * Λ.lam12, u * Λ.lam21, u * Λ.lam22⟩ := by
  classical
  rw [isMatrixSBBDStar_iff_gram_eq]
  refine ⟨isZeroOneMatrix_stackedPermutedDesignMatrix h.1 perms, ?_⟩
  rw [h.gram_stackedPermutedDesignMatrix_eq perms, (isMatrixSBBDStar_iff_gram_eq.mp h).2]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi hj; simp
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

/-- Stacking `u` permuted copies of an SBBD design matrix `X` with parameters `Λ` yields an SBBD
design matrix with parameters `⟨u * Λ.mu, u * Λ.lam12, u * Λ.lam21, u * Λ.lam22⟩`. -/
theorem IsMatrixSBBD.of_stackedPermutedDesignMatrix {V₁ V₂ ι : Type*} [Fintype ι]
    {u : ℕ} {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBD X Λ) (perms : Fin u → Equiv.Perm V₂) :
    IsMatrixSBBD (stackedPermutedDesignMatrix X perms)
      ⟨u * Λ.mu, u * Λ.lam12, u * Λ.lam21, u * Λ.lam22⟩ := by
  have hstar := h.isMatrixSBBDStar.of_stackedPermutedDesignMatrix perms
  rw [isMatrixSBBD_iff]
  refine ⟨hstar.1, isSBBD_iff.mpr ⟨fun tk ↦ ?_, (isMatrixSBBDStar_iff.mp hstar).2⟩⟩
  have hperm := h.of_permutedDesignMatrix (perms tk.1)
  have hblk : blocksOfMatrix (stackedPermutedDesignMatrix X perms) tk =
      blocksOfMatrix (permutedDesignMatrix X (perms tk.1)) tk.2 := by
    ext (i | j) (i' | j') <;> simp
  rw [hblk]; exact (isSBBD_iff.mp (isMatrixSBBD_iff.mp hperm).2).1 tk.2

/-- Specializing `stackedPermutedDesignMatrix` to `constructedBlocks blocks M` under `b - r < s`
produces an $\mathrm{SBBD}(s, v, \eta u (b^2 - b) ; \Lambda)$ with
$\Lambda = (\eta u r (b - 1), \eta u \lambda (b - 1), \eta u r (r - 1), \eta u (r^2 - \lambda))$. -/
theorem isSBBDWithParams_stackedPermutedConstructedBlocks {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {r lam η s v b u : ℕ}
    (hD : IsRLambdaDesign blocks r lam) (hv : Fintype.card V = v)
    (hM : IsOrderedDesign M η s b) (hs : b - r < s) (perms : Fin u → Equiv.Perm V) :
    IsSBBDWithParams
      (blocksOfMatrix
        (stackedPermutedDesignMatrix (designMatrix ℝ (constructedBlocks blocks M)) perms))
      s v (η * u * (b ^ 2 - b)) (constructedParams (η * u) b r lam) := by
  have hmat := (isMatrixSBBD_constructedBlocks hD hM hs).of_stackedPermutedDesignMatrix perms
  have hparams : (⟨u * (constructedParams η b r lam).mu,
      u * (constructedParams η b r lam).lam12,
      u * (constructedParams η b r lam).lam21,
      u * (constructedParams η b r lam).lam22⟩ : SBBDParams) =
      constructedParams (η * u) b r lam := by
    ext <;> simp [constructedParams_def] <;> ring
  rw [hparams] at hmat; rw [isSBBDWithParams_iff]
  refine ⟨hM.card_col_eq, hv, ?_, (isMatrixSBBD_iff.mp hmat).2⟩
  rw [Fintype.card_prod, Fintype.card_fin, hM.card_row_eq]; ring

end PermutedAndStackedDesigns

/-! ### 5. Concrete Verification of the $12 \times 12$ Constructed Design on $K_{4, 3}$ -/

section ConcreteExample48

/-- Four-block $(3, 2)$-design on `Fin 3`: `{{0, 1}, {1, 2}, {0, 2}, {0, 1, 2}}`. -/
def example48Blocks : Fin 4 → Finset (Fin 3)
  | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2} | 3 => {0, 1, 2}

theorem example48Blocks_def :
    example48Blocks = fun (i : Fin 4) ↦ match i with
      | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2} | 3 => {0, 1, 2} := rfl

@[simp, grind =] theorem mem_example48Blocks_iff (i : Fin 4) (x : Fin 3) :
    x ∈ example48Blocks i ↔
      (i = 0 ∧ (x = 0 ∨ x = 1)) ∨ (i = 1 ∧ (x = 1 ∨ x = 2)) ∨
        (i = 2 ∧ (x = 0 ∨ x = 2)) ∨ i = 3 := by
  revert i x; decide

/-- `example48Blocks` is an $(r, \lambda)$-design with $r = 3$ and $\lambda = 2$ on `v = 3` points
and `b = 4` blocks. -/
theorem isRLambdaDesign_example48Blocks : IsRLambdaDesign example48Blocks 3 2 := by
  rw [isRLambdaDesign_iff]; decide

/-- Explicit $4 \times 3$ incidence matrix entries of `example48Blocks`: rows `[1, 1, 0]`,
`[0, 1, 1]`, `[1, 0, 1]`, and `[1, 1, 1]`. -/
theorem incidenceMatrix_example48Blocks_eq :
    incidenceMatrix ℝ example48Blocks = !![(1 : ℝ), 1, 0; 0, 1, 1; 1, 0, 1; 1, 1, 1] := by
  ext i x; rw [incidenceMatrix_apply]; fin_cases i <;> fin_cases x <;> simp

/-- Explicit $12 \times 4$ ordered design $\mathrm{OD}_1(4, 4)$ over `Fin 4` used to arrange the
four row vectors of `example48Blocks`. -/
def example48OD : Fin 12 → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3] | 1 => ![1, 0, 3, 2] | 2 => ![2, 3, 0, 1] | 3 => ![3, 2, 1, 0]
  | 4 => ![0, 2, 3, 1] | 5 => ![1, 3, 2, 0] | 6 => ![2, 0, 1, 3] | 7 => ![3, 1, 0, 2]
  | 8 => ![0, 3, 1, 2] | 9 => ![1, 2, 0, 3] | 10 => ![2, 1, 3, 0] | 11 => ![3, 0, 2, 1]

theorem example48OD_def :
    example48OD = fun (p : Fin 12) ↦ match p with
      | 0 => ![0, 1, 2, 3] | 1 => ![1, 0, 3, 2] | 2 => ![2, 3, 0, 1] | 3 => ![3, 2, 1, 0]
      | 4 => ![0, 2, 3, 1] | 5 => ![1, 3, 2, 0] | 6 => ![2, 0, 1, 3] | 7 => ![3, 1, 0, 2]
      | 8 => ![0, 3, 1, 2] | 9 => ![1, 2, 0, 3] | 10 => ![2, 1, 3, 0] | 11 => ![3, 0, 2, 1] := rfl

@[simp, grind =] theorem example48OD_apply (p : Fin 12) (q : Fin 4) :
    example48OD p q =
      (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0],
        ![0, 2, 3, 1], ![1, 3, 2, 0], ![2, 0, 1, 3], ![3, 1, 0, 2],
        ![0, 3, 1, 2], ![1, 2, 0, 3], ![2, 1, 3, 0], ![3, 0, 2, 1]] :
        Fin 12 → Fin 4 → Fin 4) p q := by
  fin_cases p <;> rfl

/-- `example48OD` is a valid ordered design $\mathrm{OD}_1(4, 4)$. -/
theorem isOrderedDesign_example48OD : IsOrderedDesign example48OD 1 4 4 := by
  rw [isOrderedDesign_iff]; decide

/-- Combining `example48Blocks` and `example48OD` constructs an
$\mathrm{SBBD}(4, 3, 12 ; (9, 6, 6, 7))$ on $K_{4, 3}$. -/
theorem isSBBDWithParams_example48 :
    IsSBBDWithParams (constructedBlocks example48Blocks example48OD) 4 3 12 ⟨9, 6, 6, 7⟩ := by
  have h := isSBBDWithParams_constructedBlocks isRLambdaDesign_example48Blocks
    (Fintype.card_fin 3) isOrderedDesign_example48OD (by decide : 4 - 3 < 4)
  simpa [constructedParams_def] using h

/-- Matrix-level SBBD property for `constructedBlocks example48Blocks example48OD` with
$\Lambda = (9, 6, 6, 7)$. -/
theorem isMatrixSBBD_example48 :
    IsMatrixSBBD (designMatrix ℝ (constructedBlocks example48Blocks example48OD)) ⟨9, 6, 6, 7⟩ := by
  have h := isMatrixSBBD_constructedBlocks isRLambdaDesign_example48Blocks
    isOrderedDesign_example48OD (by decide : 4 - 3 < 4)
  simpa [constructedParams_def] using h

/-- Double completely symmetric $12 \times 12$ information matrix identity for the $K_{4, 3}$
design `constructedBlocks example48Blocks example48OD`:
$X^T X = I_4 \otimes (9 I_3 + 6(J_3 - I_3)) + (J_4 - I_4) \otimes (6 I_3 + 7(J_3 - I_3))$. -/
theorem gram_example48 :
    (designMatrix ℝ (constructedBlocks example48Blocks example48OD))ᵀ *
        designMatrix ℝ (constructedBlocks example48Blocks example48OD) =
      doubleCompletelySymmetricMatrix (Fin 4) (Fin 3) 9 6 6 7 := by
  have hstar : IsSBBDStar (constructedBlocks example48Blocks example48OD) ⟨9, 6, 6, 7⟩ :=
    (isSBBD_iff.mp (isSBBDWithParams_iff.mp isSBBDWithParams_example48).2.2.2).2
  simpa using hstar.gram_designMatrix_eq

/-- Column-index dimension witness for `gram_example48`: the $K_{4, 3}$ design matrix has
`Fintype.card (Fin 4 × Fin 3) = 12` columns, distinct from `Fintype.card (Fin 3 × Fin 3) = 9`. -/
theorem example48_gram_outer_dim :
    Fintype.card (Fin 4 × Fin 3) = 12 ∧ Fintype.card (Fin 3 × Fin 3) = 9 ∧
      Fintype.card (Fin 4 × Fin 3) ≠ Fintype.card (Fin 3 × Fin 3) := by
  decide

end ConcreteExample48

end Papers.arxiv_2308_16401
