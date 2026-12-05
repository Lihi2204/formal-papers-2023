module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick T. Perkins, Xiang Gao, "Dual
   Dictionaries in Linear Programming", arXiv:2310.02268v1, https://arxiv.org/abs/2310.02268v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02268.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Homogeneous Orthogonal Subspaces Formulation of Primal and Dual Linear Programs

Formalization of Section 2 of Patrick T. Perkins and Xiang Gao, *Dual Dictionaries in Linear
Programming* (`arXiv:2310.02268v1`, math.OC, 2023), following Todd's self-dual orthogonal-subspace
embedding:

1. **Matrix row space** `rowSpace M : Submodule R (κ → R)` as the image of `Matrix.mulVecLin Mᵀ`,
   with invariance under invertible left multiplication `rowSpace (L * M) = rowSpace M` and
   orthogonality `y ∈ rowSpace M → M *ᵥ x = 0 → y ⬝ᵥ x = 0`.
2. **Homogeneous constraint matrix** `homogMatrix A₀ b c` (`R` in Section 2) and augmented vectors
   `homogVec x₀ x xLast` in `Unit ⊕ (n ⊕ m) ⊕ Unit → R`.
3. **Primal characterization in `ker(R)`** (Equation (2.1)): `homogMatrix_mulVec_eq_zero_iff` and
   `homogPrimalFeasible_iff_isMaxPrimalFeasible`.
4. **Dual characterization in `rowSpace R`** (Equations (2.2)–(2.4)):
   `homogMatrix_transpose_mulVec`, `mem_rowSpace_homogMatrix_iff`, and
   `homogDualFeasible_iff_isMaxDualFeasible`.

## Main declarations

- `Papers.arxiv_2310_02268.rowSpace`, `Papers.arxiv_2310_02268.mem_rowSpace_iff`,
  `Papers.arxiv_2310_02268.rowSpace_mul_eq_of_isUnit_det`,
  `Papers.arxiv_2310_02268.dotProduct_eq_zero_of_mem_rowSpace_of_mulVec_eq_zero`.
- `Papers.arxiv_2310_02268.homogVec`, `Papers.arxiv_2310_02268.homogMatrix`.
- `Papers.arxiv_2310_02268.homogMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2310_02268.homogPrimalFeasible_iff_isMaxPrimalFeasible`.
- `Papers.arxiv_2310_02268.mem_rowSpace_homogMatrix_iff`,
  `Papers.arxiv_2310_02268.homogDualFeasible_iff_isMaxDualFeasible`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2310.02268v1`):
- Section 2 (`main.tex:136–152`), Equation (2.1): `homogVec`, `homogMatrix`,
  `homogMatrix_mulVec_eq_zero_iff`, `homogPrimalFeasible_iff_isMaxPrimalFeasible`.
- Section 2 (`main.tex:154–175`), Equations (2.2)–(2.4): `rowSpace`,
  `homogMatrix_transpose_mulVec`, `mem_rowSpace_homogMatrix_iff`,
  `homogDualFeasible_iff_isMaxDualFeasible`,
  `dotProduct_eq_zero_of_mem_rowSpace_of_mulVec_eq_zero`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2310_02268

/-! ### Row space of a matrix and orthogonality with the kernel -/

section RowSpace
variable {ι κ κ' R : Type*}

/-- The row space of an `ι × κ` matrix `M`, defined as the `R`-submodule of `κ → R` spanned by the
rows of `M` (equivalently, the range of `Matrix.mulVecLin Mᵀ`). -/
def rowSpace [Fintype ι] [CommRing R] (M : Matrix ι κ R) : Submodule R (κ → R) :=
  LinearMap.range (Matrix.mulVecLin Mᵀ)

lemma rowSpace_def [Fintype ι] [CommRing R] (M : Matrix ι κ R) :
    rowSpace M = LinearMap.range (Matrix.mulVecLin Mᵀ) := by
  rw [rowSpace]

@[simp, grind =] lemma mem_rowSpace_iff [Fintype ι] [CommRing R]
    {M : Matrix ι κ R} {v : κ → R} :
    v ∈ rowSpace M ↔ ∃ u : ι → R, Mᵀ *ᵥ u = v := by
  rw [rowSpace, LinearMap.mem_range]
  rfl

/-- Left-multiplying `M` by any matrix `L` produces rows in the row space of `M`. -/
theorem rowSpace_mul_le [Fintype ι] [Fintype κ'] [CommRing R]
    (L : Matrix κ' ι R) (M : Matrix ι κ R) :
    rowSpace (L * M) ≤ rowSpace M := by
  intro v hv
  rw [mem_rowSpace_iff] at hv ⊢
  rcases hv with ⟨u, rfl⟩
  refine ⟨Lᵀ *ᵥ u, ?_⟩
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Left-multiplying `M` by a square matrix `L` with unit determinant preserves the row space:
`rowSpace (L * M) = rowSpace M`. -/
theorem rowSpace_mul_eq_of_isUnit_det [Fintype ι] [DecidableEq ι] [CommRing R]
    {L : Matrix ι ι R} (hL : IsUnit L.det) (M : Matrix ι κ R) :
    rowSpace (L * M) = rowSpace M := by
  refine le_antisymm (rowSpace_mul_le L M) ?_
  have hM : M = L⁻¹ * (L * M) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL, Matrix.one_mul]
  calc
    rowSpace M = rowSpace (L⁻¹ * (L * M)) := by rw [← hM]
    _ ≤ rowSpace (L * M) := rowSpace_mul_le L⁻¹ (L * M)

/-- Column permutation invariance of the row space: `v ∈ rowSpace (M.submatrix id e)` if and only
if `v ∘ e.symm ∈ rowSpace M`. -/
theorem mem_rowSpace_submatrix_cols_iff [Fintype ι] [CommRing R]
    (M : Matrix ι κ R) (e : κ' ≃ κ) (v : κ' → R) :
    v ∈ rowSpace (M.submatrix id e) ↔ (v ∘ e.symm) ∈ rowSpace M := by
  simp only [mem_rowSpace_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  · ext j
    have h := congr_fun hu (e.symm j)
    simpa [Matrix.mulVec, dotProduct] using h
  · ext k
    have h := congr_fun hu (e k)
    simpa [Matrix.mulVec, dotProduct] using h

/-- Orthogonality between `rowSpace M` and `ker M`: every vector `y ∈ rowSpace M` is orthogonal
(`y ⬝ᵥ x = 0`) to every vector `x` satisfying `M *ᵥ x = 0`. -/
theorem dotProduct_eq_zero_of_mem_rowSpace_of_mulVec_eq_zero [Fintype ι] [Fintype κ] [CommRing R]
    {M : Matrix ι κ R} {y x : κ → R} (hy : y ∈ rowSpace M) (hx : M *ᵥ x = 0) :
    y ⬝ᵥ x = 0 := by
  rw [mem_rowSpace_iff] at hy
  rcases hy with ⟨u, rfl⟩
  have hdot : (Mᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, mul_left_comm,
      mul_comm]
    rw [Finset.sum_comm]
  rw [hdot, hx, dotProduct_zero]

end RowSpace

/-! ### Homogeneous constraint matrix `R` and augmented vectors -/

section HomogMatrix
variable {m n R : Type*}

/-- Augmented homogeneous vector `[x₀, x, x_{m+n+1}]` in `Unit ⊕ (n ⊕ m) ⊕ Unit → R`. -/
def homogVec (x₀ : R) (x : n ⊕ m → R) (xLast : R) : Unit ⊕ (n ⊕ m) ⊕ Unit → R :=
  Sum.elim (fun _ ↦ x₀) (Sum.elim x (fun _ ↦ xLast))

lemma homogVec_def (x₀ : R) (x : n ⊕ m → R) (xLast : R) :
    homogVec x₀ x xLast = Sum.elim (fun _ ↦ x₀) (Sum.elim x (fun _ ↦ xLast)) := by
  rw [homogVec]

@[simp] lemma homogVec_inl (x₀ : R) (x : n ⊕ m → R) (xLast : R) (u : Unit) :
    homogVec x₀ x xLast (.inl u) = x₀ := by
  rw [homogVec, Sum.elim_inl]

@[simp] lemma homogVec_inr_inl (x₀ : R) (x : n ⊕ m → R) (xLast : R) (k : n ⊕ m) :
    homogVec x₀ x xLast (.inr (.inl k)) = x k := by
  rw [homogVec, Sum.elim_inr, Sum.elim_inl]

@[simp] lemma homogVec_inr_inr (x₀ : R) (x : n ⊕ m → R) (xLast : R) (u : Unit) :
    homogVec x₀ x xLast (.inr (.inr u)) = xLast := by
  rw [homogVec, Sum.elim_inr, Sum.elim_inr]

/-- Dot product of two augmented homogeneous vectors decomposes as
`y₀ * x₀ + y ⬝ᵥ x + yLast * xLast`. -/
@[simp] theorem homogVec_dotProduct_homogVec [Fintype m] [Fintype n] [NonAssocSemiring R]
    (y₀ x₀ : R) (y x : n ⊕ m → R) (yLast xLast : R) :
    homogVec y₀ y yLast ⬝ᵥ homogVec x₀ x xLast = y₀ * x₀ + y ⬝ᵥ x + yLast * xLast := by
  simp [homogVec, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- The homogeneous `(m + 1) × (n + m + 2)` matrix
`R = [[0ᵀ, A₀, I, -b], [1, -cᵀ, 0, 0]]` of Section 2 (`main.tex:137–142`). -/
def homogMatrix [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) :
    Matrix (m ⊕ Unit) (Unit ⊕ (n ⊕ m) ⊕ Unit) R
  | .inl _, .inl _ => 0
  | .inl i, .inr (.inl k) => slackMatrix A₀ i k
  | .inl i, .inr (.inr _) => -b i
  | .inr _, .inl _ => 1
  | .inr _, .inr (.inl k) => -extCost c k
  | .inr _, .inr (.inr _) => 0

@[simp] lemma homogMatrix_inl_inl [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (i : m) (u : Unit) :
    homogMatrix A₀ b c (.inl i) (.inl u) = 0 := by
  rw [homogMatrix]

@[simp] lemma homogMatrix_inl_inr_inl [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (i : m) (k : n ⊕ m) :
    homogMatrix A₀ b c (.inl i) (.inr (.inl k)) = slackMatrix A₀ i k := by
  rw [homogMatrix]

@[simp] lemma homogMatrix_inl_inr_inr [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (i : m) (u : Unit) :
    homogMatrix A₀ b c (.inl i) (.inr (.inr u)) = -b i := by
  rw [homogMatrix]

@[simp] lemma homogMatrix_inr_inl [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (u₁ u₂ : Unit) :
    homogMatrix A₀ b c (.inr u₁) (.inl u₂) = 1 := by
  rw [homogMatrix]

@[simp] lemma homogMatrix_inr_inr_inl [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (u : Unit) (k : n ⊕ m) :
    homogMatrix A₀ b c (.inr u) (.inr (.inl k)) = -extCost c k := by
  rw [homogMatrix]

@[simp] lemma homogMatrix_inr_inr_inr [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (u₁ u₂ : Unit) :
    homogMatrix A₀ b c (.inr u₁) (.inr (.inr u₂)) = 0 := by
  rw [homogMatrix]

/-- Action of `homogMatrix A₀ b c` on `homogVec x₀ x xLast`. -/
theorem homogMatrix_mulVec_homogVec [Fintype m] [Fintype n] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (x₀ : R) (x : n ⊕ m → R) (xLast : R) :
    homogMatrix A₀ b c *ᵥ homogVec x₀ x xLast =
      Sum.elim (fun i ↦ (slackMatrix A₀ *ᵥ x) i - b i * xLast)
        (fun _ ↦ x₀ - extCost c ⬝ᵥ x) := by
  ext (i | _)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Characterization of `homogVec x₀ x 1 ∈ ker R` (Equation (2.1), `main.tex:144–152`):
`R *ᵥ [x₀, x, 1] = 0` if and only if `[A₀  I] *ᵥ x = b` and `x₀ = c_ext ⬝ᵥ x`. -/
theorem homogMatrix_mulVec_eq_zero_iff [Fintype m] [Fintype n] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (x₀ : R) (x : n ⊕ m → R) :
    homogMatrix A₀ b c *ᵥ homogVec x₀ x 1 = 0 ↔
      slackMatrix A₀ *ᵥ x = b ∧ x₀ = extCost c ⬝ᵥ x := by
  rw [homogMatrix_mulVec_homogVec]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hAx, hx₀⟩ ↦ ?_⟩
  · ext i
    have hi := congr_fun h (.inl i)
    simp only [Sum.elim_inl, mul_one, Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  · have hu := congr_fun h (.inr ())
    simp only [Sum.elim_inr, Pi.zero_apply, sub_eq_zero] at hu
    exact hu
  · ext (i | _)
    · simp [congr_fun hAx i]
    · simp [hx₀]

/-- Equivalence between the homogeneous primal formulation (`x̄ ∈ ker R`, `x_{m+n+1} = 1`,
`x ≥ 0`) and inequality-form primal feasibility `IsMaxPrimalFeasible A₀ b xDec` with slack
`xSlack = b - A₀ *ᵥ xDec` and objective value `x₀ = c ⬝ᵥ xDec` (Equation (2.1)). -/
theorem homogPrimalFeasible_iff_isMaxPrimalFeasible [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (x₀ : R) (xDec : n → R) (xSlack : m → R) :
    (homogMatrix A₀ b c *ᵥ homogVec x₀ (Sum.elim xDec xSlack) 1 = 0 ∧
      ∀ k, 0 ≤ Sum.elim xDec xSlack k) ↔
      IsMaxPrimalFeasible A₀ b xDec ∧ xSlack = b - A₀ *ᵥ xDec ∧ x₀ = c ⬝ᵥ xDec := by
  rw [homogMatrix_mulVec_eq_zero_iff, slackMatrix_mulVec_sumElim, extCost_dotProduct_sumElim,
    isMaxPrimalFeasible_iff]
  refine ⟨fun ⟨⟨hAx, hx₀⟩, hnonneg⟩ ↦ ?_, fun ⟨⟨hAxb, hxDec⟩, hxSlack, hx₀⟩ ↦ ?_⟩
  · have hxSlack : xSlack = b - A₀ *ᵥ xDec := eq_sub_of_add_eq' hAx
    refine ⟨⟨fun i ↦ ?_, fun j ↦ hnonneg (.inl j)⟩, hxSlack, hx₀⟩
    have hs : 0 ≤ xSlack i := hnonneg (.inr i)
    rw [hxSlack, Pi.sub_apply, sub_nonneg] at hs
    exact hs
  · refine ⟨⟨?_, hx₀⟩, ?_⟩
    · rw [hxSlack, add_sub_cancel]
    · rintro (j | i)
      · exact hxDec j
      · rw [Sum.elim_inr, hxSlack, Pi.sub_apply, sub_nonneg]
        exact hAxb i

/-- Explicit formula for any vector `[uᵀ, u₀] * R` in the row space of `R` (Equation (2.2),
`main.tex:155–164`): `[u₀, uᵀ A₀ - u₀ cᵀ, uᵀ, -uᵀ b]`. -/
theorem homogMatrix_transpose_mulVec [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (u : m → R) (u₀ : R) :
    (homogMatrix A₀ b c)ᵀ *ᵥ Sum.elim u (fun _ ↦ u₀) =
      homogVec u₀ (Sum.elim (A₀ᵀ *ᵥ u - u₀ • c) u) (-(u ⬝ᵥ b)) := by
  ext (_ | (j | i) | _)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

/-- Characterization of `homogVec 1 y w ∈ rowSpace R` (Equations (2.3)–(2.4), `main.tex:165–175`):
`[1, y, w] ∈ rowSpace R` if and only if `y_dec = -c + A₀ᵀ *ᵥ y_slack` and `w = -b ⬝ᵥ y_slack`. -/
theorem mem_rowSpace_homogMatrix_iff [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (yDec : n → R) (ySlack : m → R) (w : R) :
    homogVec 1 (Sum.elim yDec ySlack) w ∈ rowSpace (homogMatrix A₀ b c) ↔
      yDec = -c + A₀ᵀ *ᵥ ySlack ∧ w = -(b ⬝ᵥ ySlack) := by
  rw [mem_rowSpace_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hyDec, hw⟩ ↦ ?_⟩
  · have hvec : u ∘ Sum.inl = ySlack ∧ u (.inr ()) = 1 := by
      refine ⟨?_, ?_⟩
      · ext i
        have hi := congr_fun hu (.inr (.inl (.inr i)))
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          homogMatrix_inl_inr_inl, slackMatrix_apply_inr, Matrix.one_apply, homogMatrix_inr_inr_inl,
          extCost_inr, neg_zero, homogVec_inr_inl, Sum.elim_inr] at hi
        simpa [eq_comm] using hi
      · have h0 := congr_fun hu (.inl ())
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          homogMatrix_inl_inl, zero_mul, Finset.sum_const_zero, homogMatrix_inr_inl, one_mul,
          Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, zero_add,
          homogVec_inl] at h0
        exact h0
    have hu_eq : u = Sum.elim ySlack (fun _ ↦ 1) := by
      ext (i | _)
      · exact congr_fun hvec.1 i
      · exact hvec.2
    rw [hu_eq, homogMatrix_transpose_mulVec, one_smul] at hu
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congr_fun hu (.inr (.inl (.inl j)))
      simp only [homogVec_inr_inl, Sum.elim_inl, Pi.sub_apply] at hj
      rw [← hj, Pi.add_apply, Pi.neg_apply, sub_eq_neg_add]
    · have hw' := congr_fun hu (.inr (.inr ()))
      simp only [homogVec_inr_inr] at hw'
      rw [← hw', dotProduct_comm]
  · refine ⟨Sum.elim ySlack (fun _ ↦ 1), ?_⟩
    rw [homogMatrix_transpose_mulVec, one_smul, hw, hyDec]
    congr 1
    · ext (j | i)
      · simp [sub_eq_neg_add]
      · simp
    · rw [dotProduct_comm]

/-- Equivalence between the homogeneous dual formulation (`ȳ ∈ rowSpace R`, `y₀ = 1`, `y ≥ 0`)
and inequality-form dual feasibility `IsMaxDualFeasible A₀ c ySlack` with dual slack
`yDec = -c + A₀ᵀ *ᵥ ySlack` and dual objective value `w = -(b ⬝ᵥ ySlack)` (Equations (2.3)–(2.4)).
-/
theorem homogDualFeasible_iff_isMaxDualFeasible [Fintype m] [DecidableEq m]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (yDec : n → R) (ySlack : m → R) (w : R) :
    (homogVec 1 (Sum.elim yDec ySlack) w ∈ rowSpace (homogMatrix A₀ b c) ∧
      ∀ k, 0 ≤ Sum.elim yDec ySlack k) ↔
      IsMaxDualFeasible A₀ c ySlack ∧ yDec = -c + A₀ᵀ *ᵥ ySlack ∧ w = -(b ⬝ᵥ ySlack) := by
  rw [mem_rowSpace_homogMatrix_iff, isMaxDualFeasible_iff, Matrix.neg_mulVec]
  refine ⟨fun ⟨⟨hyDec, hw⟩, hnonneg⟩ ↦ ?_, fun ⟨⟨hAc, hySlack⟩, hyDec, hw⟩ ↦ ?_⟩
  · refine ⟨⟨fun j ↦ ?_, fun i ↦ hnonneg (.inr i)⟩, hyDec, hw⟩
    have hs : 0 ≤ yDec j := hnonneg (.inl j)
    rw [hyDec, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add, sub_nonneg] at hs
    simpa [Pi.neg_apply] using hs
  · refine ⟨⟨hyDec, hw⟩, ?_⟩
    rintro (j | i)
    · rw [Sum.elim_inl, hyDec, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add, sub_nonneg]
      simpa [Pi.neg_apply] using hAc j
    · exact hySlack i

/-- Weak duality derived directly from the orthogonal subspaces `ker R` and `rowSpace R`:
if `[x₀, x, 1] ∈ ker R` with `x ≥ 0` and `[1, y, w] ∈ rowSpace R` with `y ≥ 0`, then
`x₀ + w ≤ 0` (i.e., `-w ≤ x₀`, `-b ⬝ᵥ y_slack ≤ c ⬝ᵥ x_dec`). -/
theorem homog_weak_duality [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A₀ : Matrix m n R} {b : m → R} {c : n → R} {x₀ w : R} {x y : n ⊕ m → R}
    (hx_ker : homogMatrix A₀ b c *ᵥ homogVec x₀ x 1 = 0)
    (hx_nonneg : ∀ k, 0 ≤ x k)
    (hy_row : homogVec 1 y w ∈ rowSpace (homogMatrix A₀ b c))
    (hy_nonneg : ∀ k, 0 ≤ y k) :
    x₀ + w ≤ 0 := by
  have horth := dotProduct_eq_zero_of_mem_rowSpace_of_mulVec_eq_zero hy_row hx_ker
  rw [homogVec_dotProduct_homogVec, one_mul, mul_one] at horth
  have hyx : 0 ≤ y ⬝ᵥ x := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hy_nonneg k) (hx_nonneg k)
  calc
    x₀ + w ≤ x₀ + w + y ⬝ᵥ x := le_add_of_nonneg_right hyx
    _ = x₀ + y ⬝ᵥ x + w := by ring
    _ = 0 := horth

end HomogMatrix

end Papers.arxiv_2310_02268
