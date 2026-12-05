module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Block Preconditioners, Component-Block Lumping, and Discrete Inf-Sup Solvability

This module formalizes the $2 \times 2$ mixed VEF block linear system, lower block triangular
preconditioner, component-block boundary mass lumping with zero-fill-in inversion, and discrete
inf-sup solvability criteria for mixed Poisson systems from Samuel Olivier and Terry S. Haut,
*High-Order Mixed Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`).

## Main declarations

* `Papers.arxiv_2301_04758.vefBlockMatrix`, `Papers.arxiv_2301_04758.vefSchurComplement`,
  `Papers.arxiv_2301_04758.lowerBlockTriPrec`,
  `Papers.arxiv_2301_04758.lowerBlockTriPrec_inv_mul_vefBlockMatrix`,
  `Papers.arxiv_2301_04758.preconditioned_vefBlockMatrix_sub_one_sq`,
  `Papers.arxiv_2301_04758.lowerBlockTriPrec_mulVec_eq_iff`
* `Papers.arxiv_2301_04758.rowLump`, `Papers.arxiv_2301_04758.rowLump_row_sum`,
  `Papers.arxiv_2301_04758.componentBlockLump`,
  `Papers.arxiv_2301_04758.componentBlockLump_subblock_row_sums`,
  `Papers.arxiv_2301_04758.componentBlockLumpDet`,
  `Papers.arxiv_2301_04758.componentBlockLumpInv`,
  `Papers.arxiv_2301_04758.componentBlockLumpInv_offDiag_eq_zero`,
  `Papers.arxiv_2301_04758.componentBlockLump_mul_inv`,
  `Papers.arxiv_2301_04758.inv_mul_componentBlockLump`,
  `Papers.arxiv_2301_04758.componentBlockLump_inv_eq`
* `Papers.arxiv_2301_04758.mixedPoissonMatrix`,
  `Papers.arxiv_2301_04758.mixedPoissonMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2301_04758.isUnit_mixedPoissonMatrix_iff_injective`,
  `Papers.arxiv_2301_04758.isUnit_mixedPoissonMatrix_iff_hasFullRowRank`,
  `Papers.arxiv_2301_04758.existsUnique_mixedPoissonMatrix_iff_injective`
* `Papers.arxiv_2301_04758.exists_componentBlockLump_witness`,
  `Papers.arxiv_2301_04758.exists_mixedPoisson_infsup_witness`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  *  (lines 683–786): , , ,
    , , , ,
    .
  *  (lines 1738–1793): ,
    .

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2301_04758

private lemma mul_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

private lemma inv_mul_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)

private lemma sum_elim_eq_iff {n m α : Type*} {a₁ b₁ : n → α} {a₂ b₂ : m → α} :
    Sum.elim a₁ a₂ = Sum.elim b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

/-! ### 1. VEF 2×2 Block System and Lower Block Triangular Preconditioner -/

section BlockSystemBasic
variable {n m R : Type*} (A : Matrix n n R) (G : Matrix n m R) (D : Matrix m n R)
  (Ma Stilde : Matrix m m R)

/-- The $2 \times 2$ VEF block operator `[[A, G], [D, Ma]]`. -/
def vefBlockMatrix : Matrix (n ⊕ m) (n ⊕ m) R := Matrix.fromBlocks A G D Ma

/-- Definitional unfolding of `vefBlockMatrix`. -/
theorem vefBlockMatrix_def : vefBlockMatrix A G D Ma = Matrix.fromBlocks A G D Ma := rfl

/-- Top-left block entry of `vefBlockMatrix`. -/
@[simp, grind =] theorem vefBlockMatrix_apply₁₁ (i j : n) :
    vefBlockMatrix A G D Ma (Sum.inl i) (Sum.inl j) = A i j := rfl

/-- Top-right block entry of `vefBlockMatrix`. -/
@[simp, grind =] theorem vefBlockMatrix_apply₁₂ (i : n) (j : m) :
    vefBlockMatrix A G D Ma (Sum.inl i) (Sum.inr j) = G i j := rfl

/-- Bottom-left block entry of `vefBlockMatrix`. -/
@[simp, grind =] theorem vefBlockMatrix_apply₂₁ (i : m) (j : n) :
    vefBlockMatrix A G D Ma (Sum.inr i) (Sum.inl j) = D i j := rfl

/-- Bottom-right block entry of `vefBlockMatrix`. -/
@[simp, grind =] theorem vefBlockMatrix_apply₂₂ (i j : m) :
    vefBlockMatrix A G D Ma (Sum.inr i) (Sum.inr j) = Ma i j := rfl

/-- Block matrix-vector multiplication for `vefBlockMatrix`. -/
theorem vefBlockMatrix_mulVec_sumElim [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (J : n → R) (φ : m → R) :
    vefBlockMatrix A G D Ma *ᵥ Sum.elim J φ = Sum.elim (A *ᵥ J + G *ᵥ φ) (D *ᵥ J + Ma *ᵥ φ) := by
  rw [vefBlockMatrix_def, fromBlocks_mulVec]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Lower block triangular preconditioner `[[A, 0], [D, Stilde]]`. -/
def lowerBlockTriPrec [Zero R] : Matrix (n ⊕ m) (n ⊕ m) R := Matrix.fromBlocks A 0 D Stilde

/-- Definitional unfolding of `lowerBlockTriPrec`. -/
theorem lowerBlockTriPrec_def [Zero R] :
    lowerBlockTriPrec A D Stilde = Matrix.fromBlocks A 0 D Stilde := rfl

/-- Top-left block entry of `lowerBlockTriPrec`. -/
@[simp, grind =] theorem lowerBlockTriPrec_apply₁₁ [Zero R] (i j : n) :
    lowerBlockTriPrec A D Stilde (Sum.inl i) (Sum.inl j) = A i j := rfl

/-- Top-right block entry of `lowerBlockTriPrec`. -/
@[simp, grind =] theorem lowerBlockTriPrec_apply₁₂ [Zero R] (i : n) (j : m) :
    lowerBlockTriPrec A D Stilde (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- Bottom-left block entry of `lowerBlockTriPrec`. -/
@[simp, grind =] theorem lowerBlockTriPrec_apply₂₁ [Zero R] (i : m) (j : n) :
    lowerBlockTriPrec A D Stilde (Sum.inr i) (Sum.inl j) = D i j := rfl

/-- Bottom-right block entry of `lowerBlockTriPrec`. -/
@[simp, grind =] theorem lowerBlockTriPrec_apply₂₂ [Zero R] (i j : m) :
    lowerBlockTriPrec A D Stilde (Sum.inr i) (Sum.inr j) = Stilde i j := rfl

/-- Block matrix-vector multiplication for `lowerBlockTriPrec`. -/
theorem lowerBlockTriPrec_mulVec_sumElim [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (x₁ : n → R) (x₂ : m → R) :
    lowerBlockTriPrec A D Stilde *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (A *ᵥ x₁) (D *ᵥ x₁ + Stilde *ᵥ x₂) := by
  rw [lowerBlockTriPrec_def, fromBlocks_mulVec, zero_mulVec, add_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Forward substitution equivalence: `lowerBlockTriPrec A D Stilde *ᵥ [x₁; x₂] = [r₁; r₂]`
holds if and only if `A *ᵥ x₁ = r₁` and `Stilde *ᵥ x₂ = r₂ - D *ᵥ x₁`. -/
theorem lowerBlockTriPrec_mulVec_eq_iff [Fintype n] [Fintype m] [Ring R]
    (x₁ r₁ : n → R) (x₂ r₂ : m → R) :
    lowerBlockTriPrec A D Stilde *ᵥ Sum.elim x₁ x₂ = Sum.elim r₁ r₂ ↔
      A *ᵥ x₁ = r₁ ∧ Stilde *ᵥ x₂ = r₂ - D *ᵥ x₁ := by
  rw [lowerBlockTriPrec_mulVec_sumElim, sum_elim_eq_iff]
  exact and_congr_right fun _ ↦ by rw [add_comm, eq_sub_iff_add_eq]
end BlockSystemBasic

section BlockPreconditionerRing
variable {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Schur complement `S = Ma - D * A⁻¹ * G` of `A` in `vefBlockMatrix A G D Ma`. -/
noncomputable def vefSchurComplement (A : Matrix n n R) (G : Matrix n m R) (D : Matrix m n R)
    (Ma : Matrix m m R) : Matrix m m R := Ma - D * A⁻¹ * G

/-- Definitional unfolding of `vefSchurComplement`. -/
theorem vefSchurComplement_def (A : Matrix n n R) (G : Matrix n m R) (D : Matrix m n R)
    (Ma : Matrix m m R) : vefSchurComplement A G D Ma = Ma - D * A⁻¹ * G := rfl

section PrecOps
variable [Fintype m] [DecidableEq m] {A : Matrix n n R} {G : Matrix n m R} {D : Matrix m n R}
  {Ma Stilde : Matrix m m R}

/-- Block factorization `vefBlockMatrix = lowerBlockTriPrec A D S * [[1, A⁻¹ * G], [0, 1]]`. -/
theorem vefBlockMatrix_eq_lowerBlockTriPrec_mul (G : Matrix n m R) (D : Matrix m n R)
    (Ma : Matrix m m R) (hA : IsUnit A) : vefBlockMatrix A G D Ma =
      lowerBlockTriPrec A D (vefSchurComplement A G D Ma) * Matrix.fromBlocks 1 (A⁻¹ * G) 0 1 := by
  rw [vefBlockMatrix_def, lowerBlockTriPrec_def, vefSchurComplement_def, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, mul_inv_of_isUnit hA,
    Matrix.one_mul]
  rw [fromBlocks_inj]; exact ⟨rfl, rfl, rfl, (add_sub_cancel _ _).symm⟩

/-- Unit characterization of `lowerBlockTriPrec`. -/
@[simp] theorem isUnit_lowerBlockTriPrec_iff :
    IsUnit (lowerBlockTriPrec A D Stilde) ↔ IsUnit A ∧ IsUnit Stilde := by
  rw [lowerBlockTriPrec_def, isUnit_fromBlocks_zero₁₂]

/-- Explicit inverse formula for `lowerBlockTriPrec A D Stilde` when `A` and `Stilde` are units. -/
theorem lowerBlockTriPrec_inv (hA : IsUnit A) (hS : IsUnit Stilde) :
    (lowerBlockTriPrec A D Stilde)⁻¹ = Matrix.fromBlocks A⁻¹ 0 (-(Stilde⁻¹ * D * A⁻¹)) Stilde⁻¹ :=
  by rw [lowerBlockTriPrec_def,
    inv_fromBlocks_zero₁₂_of_isUnit_iff A D Stilde ⟨fun _ ↦ hS, fun _ ↦ hA⟩]

/-- Exact preconditioned operator identity: `(lowerBlockTriPrec A D S)⁻¹ * vefBlockMatrix =
[[1, A⁻¹ * G], [0, 1]]` when `A` and `S = vefSchurComplement A G D Ma` are invertible. -/
theorem lowerBlockTriPrec_inv_mul_vefBlockMatrix (hA : IsUnit A)
    (hS : IsUnit (vefSchurComplement A G D Ma)) :
    (lowerBlockTriPrec A D (vefSchurComplement A G D Ma))⁻¹ * vefBlockMatrix A G D Ma =
      Matrix.fromBlocks 1 (A⁻¹ * G) 0 1 := by
  rw [vefBlockMatrix_eq_lowerBlockTriPrec_mul G D Ma hA, ← Matrix.mul_assoc,
    inv_mul_of_isUnit (isUnit_lowerBlockTriPrec_iff.mpr ⟨hA, hS⟩), Matrix.one_mul]

/-- Degree-2 minimal polynomial identity: `(M⁻¹ * K - 1) ^ 2 = 0` for the exact Schur-complement
lower block triangular preconditioner `M = lowerBlockTriPrec A D S`. -/
theorem preconditioned_vefBlockMatrix_sub_one_sq (hA : IsUnit A)
    (hS : IsUnit (vefSchurComplement A G D Ma)) :
    ((lowerBlockTriPrec A D (vefSchurComplement A G D Ma))⁻¹ * vefBlockMatrix A G D Ma - 1) ^ 2 =
      0 := by
  have hsub : (Matrix.fromBlocks (1 : Matrix n n R) (A⁻¹ * G) 0 (1 : Matrix m m R) - 1) =
      Matrix.fromBlocks 0 (A⁻¹ * G) 0 0 := by ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [lowerBlockTriPrec_inv_mul_vefBlockMatrix hA hS, hsub, sq, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, fromBlocks_zero]
end PrecOps
end BlockPreconditionerRing

/-! ### 2. Row Lumping and Component-Block Boundary Lumping -/

section ComponentBlockLumping
variable {ι : Type*} [Fintype ι]

/-- Nodewise $2 \times 2$ determinant of the gathered component-lumped matrix at node `i`. -/
def componentBlockLumpDet (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (∑ k, A₁₁ i k) * (∑ k, A₂₂ i k) - (∑ k, A₁₂ i k) * (∑ k, A₂₁ i k)

/-- Definitional unfolding of `componentBlockLumpDet`. -/
theorem componentBlockLumpDet_def (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι ι ℝ) (i : ι) :
    componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i =
      (∑ k, A₁₁ i k) * (∑ k, A₂₂ i k) - (∑ k, A₁₂ i k) * (∑ k, A₂₁ i k) := rfl

section DecidableNode
variable [DecidableEq ι]

/-- Diagonal row-sum lumping `(rowLump A)_{ij} = δ_{ij} ∑_k A_{ik}` of a square real matrix `A`. -/
def rowLump (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ ∑ k, A i k

/-- Definitional unfolding of `rowLump`. -/
theorem rowLump_def (A : Matrix ι ι ℝ) : rowLump A = Matrix.diagonal fun i ↦ ∑ k, A i k := rfl

/-- Diagonal entry of `rowLump A`. -/
@[simp, grind =] theorem rowLump_apply_same (A : Matrix ι ι ℝ) (i : ι) :
    rowLump A i i = ∑ k, A i k := by rw [rowLump_def, diagonal_apply_eq]

/-- Off-diagonal entries of `rowLump A` vanish. -/
theorem rowLump_apply_of_ne (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    rowLump A i j = 0 := by rw [rowLump_def, diagonal_apply_ne _ hij]

/-- Row-sum lumping preserves every row sum: `∑_j (rowLump A)_{ij} = ∑_j A_{ij}`. -/
@[simp] theorem rowLump_row_sum (A : Matrix ι ι ℝ) (i : ι) : ∑ j, rowLump A i j = ∑ j, A i j := by
  rw [rowLump_def, Finset.sum_eq_single i]
  · exact diagonal_apply_eq _ i
  · intro j _ hji; exact diagonal_apply_ne _ hji.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

section ComponentOps
variable (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι ι ℝ)

/-- Component-wise $2 \times 2$ block lumping `[[rowLump A₁₁, rowLump A₁₂], [rowLump A₂₁,
rowLump A₂₂]]` for boundary vector-current matrices in $\mathbb{R}^2$. -/
def componentBlockLump : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (rowLump A₁₁) (rowLump A₁₂) (rowLump A₂₁) (rowLump A₂₂)

/-- Definitional unfolding of `componentBlockLump`. -/
theorem componentBlockLump_def : componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ =
    Matrix.fromBlocks (rowLump A₁₁) (rowLump A₁₂) (rowLump A₂₁) (rowLump A₂₂) := rfl

/-- Component-block lumping preserves the row sums of all four vector-component sub-blocks. -/
theorem componentBlockLump_subblock_row_sums (i : ι) :
    (∑ j, componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inl i) (Sum.inl j) = ∑ j, A₁₁ i j) ∧
    (∑ j, componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inl i) (Sum.inr j) = ∑ j, A₁₂ i j) ∧
    (∑ j, componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inr i) (Sum.inl j) = ∑ j, A₂₁ i j) ∧
    (∑ j, componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inr i) (Sum.inr j) = ∑ j, A₂₂ i j) :=
  ⟨rowLump_row_sum A₁₁ i, rowLump_row_sum A₁₂ i, rowLump_row_sum A₂₁ i, rowLump_row_sum A₂₂ i⟩

/-- Closed-form sparse inverse of `componentBlockLump` without fill-in. -/
noncomputable def componentBlockLumpInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i ↦ (∑ k, A₂₂ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i)
    (Matrix.diagonal fun i ↦ -(∑ k, A₁₂ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i)
    (Matrix.diagonal fun i ↦ -(∑ k, A₂₁ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i)
    (Matrix.diagonal fun i ↦ (∑ k, A₁₁ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i)

/-- Definitional unfolding of `componentBlockLumpInv`. -/
theorem componentBlockLumpInv_def : componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ =
    Matrix.fromBlocks
      (Matrix.diagonal fun i ↦ (∑ k, A₂₂ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i)
      (Matrix.diagonal fun i ↦ -(∑ k, A₁₂ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i)
      (Matrix.diagonal fun i ↦ -(∑ k, A₂₁ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i)
      (Matrix.diagonal fun i ↦ (∑ k, A₁₁ i k) / componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i) := rfl

/-- Zero fill-in property: off-node entries (`i ≠ j`) of `componentBlockLumpInv` vanish. -/
theorem componentBlockLumpInv_offDiag_eq_zero {i j : ι} (hij : i ≠ j) :
    componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inl i) (Sum.inl j) = 0 ∧
    componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inl i) (Sum.inr j) = 0 ∧
    componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inr i) (Sum.inl j) = 0 ∧
    componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inr i) (Sum.inr j) = 0 := by
  rw [componentBlockLumpInv_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  exact ⟨diagonal_apply_ne _ hij, diagonal_apply_ne _ hij,
    diagonal_apply_ne _ hij, diagonal_apply_ne _ hij⟩
end ComponentOps

private lemma diag_block_prod_eq {d₁ d₂ d₃ d₄ : ι → ℝ} (c : ℝ)
    (h : ∀ i, d₁ i * d₂ i + d₃ i * d₄ i = c) :
    Matrix.diagonal d₁ * Matrix.diagonal d₂ + Matrix.diagonal d₃ * Matrix.diagonal d₄ =
      Matrix.diagonal fun _ ↦ c := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.add_apply, diagonal_mul_diagonal, diagonal_apply_eq, h i]
  · simp only [Matrix.add_apply, diagonal_mul_diagonal, diagonal_apply_ne _ hij, add_zero]

/-- Right-inverse identity `componentBlockLump * componentBlockLumpInv = 1`. -/
theorem componentBlockLump_mul_inv {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι ι ℝ}
    (hdet : ∀ i : ι, componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i ≠ 0) :
    componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ * componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ = 1 := by
  rw [componentBlockLump_def, componentBlockLumpInv_def, rowLump_def, rowLump_def, rowLump_def,
    rowLump_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj, ← diagonal_one,
    ← diagonal_zero]
  refine ⟨diag_block_prod_eq 1 fun i ↦ ?_, diag_block_prod_eq 0 fun i ↦ ?_,
    diag_block_prod_eq 0 fun i ↦ ?_, diag_block_prod_eq 1 fun i ↦ ?_⟩ <;>
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    first | (rw [div_eq_one_iff_eq (hdet i), componentBlockLumpDet_def]; ring)
          | (rw [div_eq_zero_iff]; left; ring)

/-- Left-inverse identity `componentBlockLumpInv * componentBlockLump = 1`. -/
theorem inv_mul_componentBlockLump {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι ι ℝ}
    (hdet : ∀ i : ι, componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i ≠ 0) :
    componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ * componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ = 1 := by
  rw [componentBlockLump_def, componentBlockLumpInv_def, rowLump_def, rowLump_def, rowLump_def,
    rowLump_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj, ← diagonal_one,
    ← diagonal_zero]
  refine ⟨diag_block_prod_eq 1 fun i ↦ ?_, diag_block_prod_eq 0 fun i ↦ ?_,
    diag_block_prod_eq 0 fun i ↦ ?_, diag_block_prod_eq 1 fun i ↦ ?_⟩ <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    first | (rw [div_eq_one_iff_eq (hdet i), componentBlockLumpDet_def]; ring)
          | (rw [div_eq_zero_iff]; left; ring)

/-- Exact matrix inverse `(componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ = componentBlockLumpInv ...`. -/
theorem componentBlockLump_inv_eq {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι ι ℝ}
    (hdet : ∀ i : ι, componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i ≠ 0) :
    (componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ = componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ :=
  Matrix.inv_eq_left_inv (inv_mul_componentBlockLump hdet)
end DecidableNode
end ComponentBlockLumping

/-! ### 3. Discrete Inf-Sup Conditions for Mixed Poisson Solvability -/

section DiscreteInfSup
variable {n m : Type*}

/-- Mixed finite element Poisson $2 \times 2$ block matrix `[[M, -Dᵀ], [D, 0]]`. -/
def mixedPoissonMatrix (M : Matrix n n ℝ) (D : Matrix m n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks M (-Dᵀ) D 0

/-- Definitional unfolding of `mixedPoissonMatrix`. -/
theorem mixedPoissonMatrix_def (M : Matrix n n ℝ) (D : Matrix m n ℝ) :
    mixedPoissonMatrix M D = Matrix.fromBlocks M (-Dᵀ) D 0 := rfl

section FiniteMixedPoisson
variable [Fintype n] [Fintype m]

/-- Block matrix-vector multiplication for `mixedPoissonMatrix M D`. -/
theorem mixedPoissonMatrix_mulVec_sumElim (M : Matrix n n ℝ) (D : Matrix m n ℝ)
    (q : n → ℝ) (u : m → ℝ) : mixedPoissonMatrix M D *ᵥ Sum.elim q u =
      Sum.elim (M *ᵥ q - Dᵀ *ᵥ u) (D *ᵥ q) := by
  rw [mixedPoissonMatrix_def, fromBlocks_mulVec, neg_mulVec, zero_mulVec, add_zero, sub_eq_add_neg]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Homogeneous mixed Poisson kernel characterization: when `M` is symmetric positive definite,
`mixedPoissonMatrix M D *ᵥ [q; u] = [0; 0]` holds if and only if `q = 0` and `Dᵀ *ᵥ u = 0`. -/
theorem mixedPoissonMatrix_mulVec_eq_zero_iff {M : Matrix n n ℝ} (D : Matrix m n ℝ)
    (hM : M.PosDef) (q : n → ℝ) (u : m → ℝ) :
    mixedPoissonMatrix M D *ᵥ Sum.elim q u = Sum.elim (0 : n → ℝ) (0 : m → ℝ) ↔
      q = 0 ∧ Dᵀ *ᵥ u = 0 := by
  rw [mixedPoissonMatrix_mulVec_sumElim, sum_elim_eq_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hq, hu⟩ ↦ ?_⟩
  · have hq0 : q = 0 := by
      by_contra hq
      have hpos : 0 < q ⬝ᵥ M *ᵥ q := by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hq
      have horth : q ⬝ᵥ (Dᵀ *ᵥ u) = 0 := by
        rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, h2, dotProduct_zero]
      have hzero : q ⬝ᵥ (M *ᵥ q - Dᵀ *ᵥ u) = 0 := by rw [h1, dotProduct_zero]
      rw [dotProduct_sub, horth, sub_zero] at hzero; linarith
    rw [hq0, mulVec_zero, zero_sub, neg_eq_zero] at h1; exact ⟨hq0, h1⟩
  · rw [hq, mulVec_zero, mulVec_zero, hu, sub_zero]; exact ⟨rfl, rfl⟩

/-- Discrete inf-sup nonsingularity theorem: when `M` is symmetric positive definite,
`mixedPoissonMatrix M D` is nonsingular if and only if `Function.Injective Dᵀ.mulVec`. -/
theorem isUnit_mixedPoissonMatrix_iff_injective [DecidableEq n] [DecidableEq m]
    {M : Matrix n n ℝ} (D : Matrix m n ℝ) (hM : M.PosDef) :
    IsUnit (mixedPoissonMatrix M D) ↔ Function.Injective Dᵀ.mulVec := by
  rw [← mulVec_injective_iff_isUnit]
  refine ⟨fun hinj u₁ u₂ hu ↦ ?_, fun hinj x y hxy ↦ ?_⟩
  · have hsub : Dᵀ *ᵥ (u₁ - u₂) = 0 := by rw [mulVec_sub, hu, sub_self]
    have hker : mixedPoissonMatrix M D *ᵥ Sum.elim (0 : n → ℝ) (u₁ - u₂) =
        mixedPoissonMatrix M D *ᵥ Sum.elim (0 : n → ℝ) (0 : m → ℝ) := by
      rw [(mixedPoissonMatrix_mulVec_eq_zero_iff D hM 0 (u₁ - u₂)).mpr ⟨rfl, hsub⟩,
        (mixedPoissonMatrix_mulVec_eq_zero_iff D hM 0 0).mpr ⟨rfl, mulVec_zero _⟩]
    exact sub_eq_zero.mp (funext fun j ↦ congrFun (hinj hker) (Sum.inr j))
  · have hdiff : mixedPoissonMatrix M D *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hsum : x - y = Sum.elim ((x - y) ∘ Sum.inl) ((x - y) ∘ Sum.inr) :=
      (Sum.elim_comp_inl_inr (x - y)).symm
    have hzero : (0 : n ⊕ m → ℝ) = Sum.elim (0 : n → ℝ) (0 : m → ℝ) := by ext (i | j) <;> rfl
    rw [hsum, hzero, mixedPoissonMatrix_mulVec_eq_zero_iff D hM] at hdiff
    have hinr : (x - y) ∘ Sum.inr = 0 := hinj (by rw [hdiff.2, mulVec_zero])
    exact sub_eq_zero.mp (by rw [hsum, hdiff.1, hinr, ← hzero])

/-- Equivalence of nonsingularity of `mixedPoissonMatrix M D` with `D.HasFullRowRank`. -/
theorem isUnit_mixedPoissonMatrix_iff_hasFullRowRank [DecidableEq n] [DecidableEq m]
    {M : Matrix n n ℝ} (D : Matrix m n ℝ) (hM : M.PosDef) :
    IsUnit (mixedPoissonMatrix M D) ↔ D.HasFullRowRank := by
  rw [isUnit_mixedPoissonMatrix_iff_injective D hM, hasFullRowRank_iff_transpose_mulVec_injective]

/-- Unique solvability equivalence for mixed Poisson systems: when `M` is symmetric positive
definite, every `f : m → ℝ` admits a unique solution `qu` to
`mixedPoissonMatrix M D *ᵥ qu = Sum.elim 0 f` if and only if `Function.Injective Dᵀ.mulVec`. -/
theorem existsUnique_mixedPoissonMatrix_iff_injective {M : Matrix n n ℝ} (D : Matrix m n ℝ)
    (hM : M.PosDef) :
    (∀ f : m → ℝ, ∃! qu : n ⊕ m → ℝ, mixedPoissonMatrix M D *ᵥ qu = Sum.elim (0 : n → ℝ) f) ↔
      Function.Injective Dᵀ.mulVec := by
  classical
  rw [← isUnit_mixedPoissonMatrix_iff_injective D hM]
  refine ⟨fun hex ↦ mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_, fun hunit f ↦ ?_⟩
  · have hdiff : mixedPoissonMatrix M D *ᵥ (x - y) = Sum.elim (0 : n → ℝ) (0 : m → ℝ) := by
      rw [mulVec_sub, hxy, sub_self]; ext (i | j) <;> rfl
    have h0 : mixedPoissonMatrix M D *ᵥ 0 = Sum.elim (0 : n → ℝ) (0 : m → ℝ) := by
      rw [mulVec_zero]; ext (i | j) <;> rfl
    obtain ⟨_, _, huniq⟩ := hex 0
    exact sub_eq_zero.mp ((huniq (x - y) hdiff).trans (huniq 0 h0).symm)
  · obtain ⟨U, hU⟩ := hunit
    refine ⟨(↑U⁻¹ : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ Sum.elim (0 : n → ℝ) f, ?_, fun qu hqu ↦ ?_⟩
    · dsimp only; rw [← hU, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rw [← hqu, ← hU, mulVec_mulVec, Units.inv_mul, one_mulVec]
end FiniteMixedPoisson
end DiscreteInfSup

/-! ### 4. Non-Vacuous Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete witness of non-diagonal `Fin 2` vector-component sub-blocks with nonzero nodewise
$2 \times 2$ determinants, zero off-node fill-in, and exact inversion. -/
theorem exists_componentBlockLump_witness :
    ∃ A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ,
      A₁₁ 0 1 ≠ 0 ∧ A₁₂ 0 0 ≠ 0 ∧
      (∀ i : Fin 2, componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i ≠ 0) ∧
      componentBlockLump A₁₁ A₁₂ A₂₁ A₂₂ * componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ = 1 ∧
      componentBlockLumpInv A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inl 0) (Sum.inr 1) = 0 := by
  let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1
  let A₁₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let A₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let A₂₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hdet : ∀ i : Fin 2, componentBlockLumpDet A₁₁ A₁₂ A₂₁ A₂₂ i ≠ 0 := by
    intro i; rw [componentBlockLumpDet_def]
    fin_cases i <;> simp [A₁₁, A₁₂, A₂₁, A₂₂, Fin.sum_univ_two] <;> norm_num
  exact ⟨A₁₁, A₁₂, A₂₁, A₂₂, by norm_num [A₁₁], by norm_num [A₁₂], hdet,
    componentBlockLump_mul_inv hdet,
    (componentBlockLumpInv_offDiag_eq_zero A₁₁ A₁₂ A₂₁ A₂₂ (by decide : (0 : Fin 2) ≠ 1)).2.1⟩

/-- Concrete witness of mixed Poisson inf-sup solvability versus singularity on `Fin 2 × Fin 1`,
exhibiting unique solvability for full-row-rank `D_good` and singularity for rank-deficient
`D_bad`. -/
theorem exists_mixedPoisson_infsup_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (D_good D_bad : Matrix (Fin 1) (Fin 2) ℝ),
      M.PosDef ∧ IsUnit (mixedPoissonMatrix M D_good) ∧
      (∀ f : Fin 1 → ℝ, ∃! qu : Fin 2 ⊕ Fin 1 → ℝ,
        mixedPoissonMatrix M D_good *ᵥ qu = Sum.elim (0 : Fin 2 → ℝ) f) ∧
      ¬ IsUnit (mixedPoissonMatrix M D_bad) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D_good : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let D_bad : Matrix (Fin 1) (Fin 2) ℝ := 0
  have hM : M.PosDef := PosDef.one
  have hgood_rank : D_good.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y; refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
    ext i; rw [Fin.eq_zero i]; simp [D_good, mulVec, dotProduct]
  have hbad_not_unit : ¬ IsUnit (mixedPoissonMatrix M D_bad) := by
    rw [isUnit_mixedPoissonMatrix_iff_injective D_bad hM]; intro hinj
    have h01 : D_badᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = D_badᵀ *ᵥ 0 := by simp [D_bad]
    have h10 : (fun _ : Fin 1 ↦ (1 : ℝ)) 0 = (0 : Fin 1 → ℝ) 0 := congrFun (hinj h01) 0
    norm_num at h10
  exact ⟨M, D_good, D_bad, hM,
    (isUnit_mixedPoissonMatrix_iff_hasFullRowRank D_good hM).mpr hgood_rank,
    (existsUnique_mixedPoissonMatrix_iff_injective D_good hM).mpr
      hgood_rank.transpose_mulVec_injective, hbad_not_unit⟩
end ConcreteWitnesses

end Papers.arxiv_2301_04758
