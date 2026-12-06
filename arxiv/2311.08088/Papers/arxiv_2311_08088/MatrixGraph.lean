module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Ahmed Aboudonia, John
   Lygeros, "Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time", arXiv:2311.08088
   (v3), https://arxiv.org/abs/2311.08088. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Matrix Theory and Algebraic Graph Theory for Discrete-Time Dissipative Networks

Formalization in Lean 4 under standard Lean axioms of Appendices A–B of
*Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time* (`arXiv:2311.08088v3`).

## Main declarations

* **Real Loewner order & Schur complements**: `posSemidef_iff_isSymm_real`,
  `posDef_iff_isSymm_real`, `posSemidef_transpose_mul_mul`, `posSemidef_mul_mul_transpose`,
  `posSemidef_sub_trans`, `neg_posSemidef_iff`, `neg_posDef_iff`, `isUnit_of_neg_posDef`,
  `posDef_fromBlocks₁₁_iff`, `posDef_fromBlocks₂₂_iff`, `neg_posSemidef_fromBlocks₁₁_iff`,
  `neg_posSemidef_fromBlocks₂₂_iff`, `posSemidef_inv_sub_inv_iff`, `posDef_inv_sub_inv_iff`, and
  `neg_posDef_and_posDef_inv_iff`.
* **Block-diagonal & Kronecker products**: `blockDiagProd`, `posSemidef_blockDiagProd_iff`,
  `posDef_blockDiagProd_iff`, `fromBlocks_blockDiagProd_inv`, `isSymm_kronecker`,
  `inv_kronecker_one`, and `pinv_kronecker_one`.
* **Inertia & dualization**: `matrixInertia`, `haynsworth_inertia₁₁`, `haynsworth_inertia₂₂`,
  `ascEigenvalues`, `minEigenvalue`, `maxEigenvalue`, `dualization_strict_iff`,
  `dualization_nonstrict_iff`, and `matrixInertia_eq_of_dualization_lhs`.
* **Weighted graphs & Laplacians**: `weightedAdjMatrix`, `degreeMatrix`, `minDegree`,
  `allOnesMatrix`, `centeringProj`, `laplacian_ascEigenvalues_zero`,
  `laplacian_ascEigenvalues_one_pos_iff`, `laplacian_pinv_mul_self`, `inv_laplacian_add_allOnes`,
  `laplacian_le_two_mul_degreeMatrix`, `laplacian_pinv_add_allOnes_ge_inv_three_degreeMatrix`, and
  `kronLap_pinv_add_ge_inv_three_kronDeg`.

## Source correspondence

* Appendix A: Fact 2 (`posSemidef_transpose_mul_mul`, `posDef_transpose_mul_mul_iff`), Fact 3
  (Dualization Lemma: `dualization_strict_iff`, `dualization_nonstrict_iff`,
  `matrixInertia_eq_of_dualization_lhs`), Fact 4 (`posSemidef_fromBlocks_of_ge`,
  `posDef_fromBlocks_of_gt`), Haynsworth inertia (`haynsworth_inertia₁₁`,
  `haynsworth_inertia₂₂`), and Loewner inversion (`posSemidef_inv_sub_inv_iff`,
  `posDef_inv_sub_inv_iff`, `neg_posDef_and_posDef_inv_iff`).
* Appendix B: Fact 5 (Laplacian properties: `laplacian_isSymm`, `laplacian_posSemidef`,
  `laplacian_mulVec_ones`, `laplacian_ascEigenvalues_zero`, `laplacian_ascEigenvalues_one_pos_iff`),
  Fact 6 (`laplacian_lyapunov_one`), Proposition 3 (extended Laplacian flow:
  `extendedLaplacian_lyapunov`), Fact 7 (Laplacian pseudoinverse: `laplacian_pinv_isSymm`,
  `laplacian_pinv_posSemidef`, `laplacian_pinv_mulVec_ones`, `laplacian_pinv_mul_self`,
  `laplacian_mul_pinv`), Fact 8 (regularized Laplacian: `inv_laplacian_add_allOnes`), and
  Lemma 6 (`laplacian_le_two_mul_degreeMatrix`,
  `laplacian_pinv_add_allOnes_ge_inv_three_degreeMatrix`, `kronLap_le_two_mul_kronDeg`,
  `kronLap_pinv_add_ge_inv_three_kronDeg`).

## Formalization notes

None in this module (`dualization_nonstrict_iff` holds unconditionally for every invertible
symmetric `2 × 2` block matrix; see `README.md#formalization-notes` for the swapped `(p, 0, n)`
inertia note).
-/

public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2311_08088

/-! ### 1. Congruence, Loewner Algebra, Schur Complements, and Block Inversion -/

section CongruenceAndLoewner
variable {m n : Type*}
theorem posSemidef_iff_isSymm_real [Fintype n] {A : Matrix n n ℝ} :
    A.PosSemidef ↔ A.IsSymm ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simp [posSemidef_iff_dotProduct_mulVec, star_trivial, Matrix.isHermitian_iff_isSymm]
theorem posDef_iff_isSymm_real [Fintype n] {A : Matrix n n ℝ} :
    A.PosDef ↔ A.IsSymm ∧ ∀ ⦃x : n → ℝ⦄, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
  simp [posDef_iff_dotProduct_mulVec, star_trivial, Matrix.isHermitian_iff_isSymm]
theorem posSemidef_transpose_mul_mul [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (B : Matrix n m ℝ) : (Bᵀ * A * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B
theorem posSemidef_mul_mul_transpose [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (B : Matrix m n ℝ) : (B * A * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B
theorem posDef_transpose_mul_mul_iff_injective [Fintype m] [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (B : Matrix n m ℝ) : (Bᵀ * A * B).PosDef ↔ Function.Injective B.mulVec := by
  refine ⟨fun h x y hxy ↦ h.mulVec_injective ?_, fun hB ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hB⟩
  calc (Bᵀ * A * B) *ᵥ x = Bᵀ *ᵥ (A *ᵥ (B *ᵥ x)) := by simp [Matrix.mul_assoc, mulVec_mulVec]
    _ = Bᵀ *ᵥ (A *ᵥ (B *ᵥ y)) := by rw [hxy]
    _ = (Bᵀ * A * B) *ᵥ y := by simp [Matrix.mul_assoc, mulVec_mulVec]
theorem posDef_transpose_mul_mul_iff [Fintype m] [Fintype n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix n m ℝ) : (Bᵀ * A * B).PosDef ↔ B.rank = Fintype.card m := by
  rw [posDef_transpose_mul_mul_iff_injective hA B]
  have hsum := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  change B.rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) = Module.finrank ℝ (m → ℝ) at hsum
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  have hinj : Function.Injective B.mulVec ↔ Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by
    change Function.Injective B.mulVecLin ↔ _
    rw [← LinearMap.ker_eq_bot, Submodule.finrank_eq_zero]
  rw [hinj]; omega
theorem posDef_mul_mul_transpose_iff_injective [Fintype m] [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (B : Matrix m n ℝ) : (B * A * Bᵀ).PosDef ↔ Function.Injective B.vecMul := by
  have h := posDef_transpose_mul_mul_iff_injective hA Bᵀ; rw [transpose_transpose] at h
  exact h.trans ⟨fun h1 u v huv ↦ h1 (by simpa [mulVec_transpose] using huv),
    fun h1 u v huv ↦ h1 (by simpa [← mulVec_transpose] using huv)⟩
theorem posSemidef_sub_trans {A B C : Matrix n n ℝ} (hAB : (B - A).PosSemidef)
    (hBC : (C - B).PosSemidef) : (C - A).PosSemidef := by
  simpa only [sub_add_sub_cancel] using hBC.add hAB
private lemma posDef_sub_posSemidef_trans {A B C : Matrix n n ℝ} (hAB : (B - A).PosDef)
    (hBC : (C - B).PosSemidef) : (C - A).PosDef := by
  simpa only [sub_add_sub_cancel'] using hAB.add_posSemidef hBC
private lemma posSemidef_sub_posDef_trans {A B C : Matrix n n ℝ} (hAB : (B - A).PosSemidef)
    (hBC : (C - B).PosDef) : (C - A).PosDef := by
  simpa only [sub_add_sub_cancel] using hBC.add_posSemidef hAB
theorem posDef_sub_trans {A B C : Matrix n n ℝ} (hAB : (B - A).PosDef)
    (hBC : (C - B).PosDef) : (C - A).PosDef := posDef_sub_posSemidef_trans hAB hBC.posSemidef
theorem neg_posSemidef_iff [Fintype n] {A : Matrix n n ℝ} :
    (-A).PosSemidef ↔ A.IsSymm ∧ ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ 0 := by
  simp [posSemidef_iff_isSymm_real, neg_mulVec, dotProduct_neg]
theorem neg_posDef_iff [Fintype n] {A : Matrix n n ℝ} :
    (-A).PosDef ↔ A.IsSymm ∧ ∀ ⦃x : n → ℝ⦄, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) < 0 := by
  simp [posDef_iff_isSymm_real, neg_mulVec, dotProduct_neg]
theorem isUnit_of_neg_posDef [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : (-A).PosDef) :
    IsUnit A := by simpa using hA.isUnit.neg
private lemma matrix_inv_neg [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    (-A)⁻¹ = -(A⁻¹) := inv_eq_right_inv (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
  mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)])
theorem neg_posDef_inv [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : (-A).PosDef) :
    (-(A⁻¹)).PosDef := by have h := hA.inv; rwa [matrix_inv_neg (isUnit_of_neg_posDef hA)] at h
theorem not_posDef_sub_and_swap [Nonempty n] {A B : Matrix n n ℝ} (h1 : (B - A).PosDef)
    (h2 : (A - B).PosDef) : False := by
  have h := (h1.add h2).diag_pos (i := Classical.arbitrary n); simp at h
end CongruenceAndLoewner

section SchurComplement
variable {m n : Type*}
private lemma posDef_submatrix_equiv_self {α β : Type*} (e : α ≃ β) (M : Matrix β β ℝ) :
    (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩
theorem posDef_fromBlocks₁₁_iff [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have := Fintype.ofFinite n; constructor
  · intro h; have hA : A.PosDef := by convert h.submatrix Sum.inl_injective; ext i j; rfl
    refine ⟨hA, PosDef.of_dotProduct_mulVec_pos ((IsHermitian.fromBlocks₁₁ B D hA.isHermitian).mp
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian)) fun y hy ↦ ?_⟩
    let _ : Invertible A := hA.isUnit.invertible; let x : m → ℝ := -((A⁻¹ * B) *ᵥ y)
    have hpos := h.dotProduct_mulVec_pos (fun h0 ↦ hy (funext fun j ↦ by
      simpa using congrFun h0 (Sum.inr j)) : x ⊕ᵥ y ≠ 0)
    have hschur := schur_complement_eq₁₁ B D x y hA.isHermitian
    simp only [star_trivial, conjTranspose_eq_transpose_of_trivial,
      dotProduct_mulVec] at hpos hschur
    rw [hschur, show x + (A⁻¹ * B) *ᵥ y = 0 from neg_add_cancel _, zero_vecMul, zero_dotProduct,
      zero_add] at hpos; simpa [star_trivial, dotProduct_mulVec] using hpos
  · rintro ⟨hA, hS⟩; let _ : Invertible A := hA.isUnit.invertible
    refine PosDef.of_dotProduct_mulVec_pos (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (IsHermitian.fromBlocks₁₁ B D hA.isHermitian).mpr hS.isHermitian) fun z hz ↦ ?_
    rw [← Sum.elim_comp_inl_inr z] at hz ⊢
    have hschur := schur_complement_eq₁₁ B D (z ∘ Sum.inl) (z ∘ Sum.inr) hA.isHermitian
    simp only [star_trivial, conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec] at hschur ⊢
    rw [hschur]; by_cases hy : z ∘ Sum.inr = 0
    · rw [hy, zero_vecMul, zero_dotProduct, add_zero]
      simpa [star_trivial, dotProduct_mulVec] using hA.dotProduct_mulVec_pos
        (fun hx0 ↦ hz (by ext (i | j) <;> [exact congrFun hx0 i; exact congrFun hy j]))
    · exact add_pos_of_nonneg_of_pos
        (by rw [← dotProduct_mulVec]
            simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _)
        (by rw [← dotProduct_mulVec]; simpa only [star_trivial] using hS.dotProduct_mulVec_pos hy)
theorem posDef_fromBlocks₂₂_iff [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have := Fintype.ofFinite m
  have hre : (fromBlocks A B Bᵀ D).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) =
      fromBlocks D Bᵀ (Bᵀ)ᵀ A := by
    rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap, transpose_transpose]
  rw [← posDef_submatrix_equiv_self (Equiv.sumComm n m), hre, posDef_fromBlocks₁₁_iff,
    transpose_transpose]
theorem posSemidef_fromBlocks₁₁_iff [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) :
    (fromBlocks A B Bᵀ D).PosSemidef ↔ (D - Bᵀ * A⁻¹ * B).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.fromBlocks₁₁ B D hA
theorem posSemidef_fromBlocks₂₂_iff [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.fromBlocks₂₂ A B hD
private lemma neg_fromBlocks_eq {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    -(fromBlocks A B Bᵀ D) = fromBlocks (-A) (-B) (-B)ᵀ (-D) := by
  rw [fromBlocks_neg, transpose_neg]
private lemma neg_schur₁₁_eq [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (hA : (-A).PosDef) : -(D - Bᵀ * A⁻¹ * B) = -D - (-B)ᵀ * (-A)⁻¹ * (-B) := by
  rw [matrix_inv_neg (isUnit_of_neg_posDef hA), transpose_neg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg]; abel
private lemma neg_schur₂₂_eq [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (hD : (-D).PosDef) : -(A - B * D⁻¹ * Bᵀ) = -A - (-B) * (-D)⁻¹ * (-B)ᵀ := by
  rw [matrix_inv_neg (isUnit_of_neg_posDef hD), transpose_neg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg]; abel
theorem neg_posDef_fromBlocks₁₁_iff [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (-(fromBlocks A B Bᵀ D)).PosDef ↔ (-A).PosDef ∧ (-(D - Bᵀ * A⁻¹ * B)).PosDef := by
  rw [neg_fromBlocks_eq, posDef_fromBlocks₁₁_iff]
  exact ⟨fun ⟨hA, hS⟩ ↦ ⟨hA, by rwa [neg_schur₁₁_eq hA]⟩,
    fun ⟨hA, hS⟩ ↦ ⟨hA, by rwa [← neg_schur₁₁_eq hA]⟩⟩
theorem neg_posDef_fromBlocks₂₂_iff [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (-(fromBlocks A B Bᵀ D)).PosDef ↔ (-D).PosDef ∧ (-(A - B * D⁻¹ * Bᵀ)).PosDef := by
  rw [neg_fromBlocks_eq, posDef_fromBlocks₂₂_iff]
  exact ⟨fun ⟨hD, hS⟩ ↦ ⟨hD, by rwa [neg_schur₂₂_eq hD]⟩,
    fun ⟨hD, hS⟩ ↦ ⟨hD, by rwa [← neg_schur₂₂_eq hD]⟩⟩
theorem neg_posSemidef_fromBlocks₁₁_iff [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hA : (-A).PosDef) :
    (-(fromBlocks A B Bᵀ D)).PosSemidef ↔ (-(D - Bᵀ * A⁻¹ * B)).PosSemidef := by
  rw [neg_fromBlocks_eq, posSemidef_fromBlocks₁₁_iff hA, ← neg_schur₁₁_eq hA]
theorem neg_posSemidef_fromBlocks₂₂_iff [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hD : (-D).PosDef) :
    (-(fromBlocks A B Bᵀ D)).PosSemidef ↔ (-(A - B * D⁻¹ * Bᵀ)).PosSemidef := by
  rw [neg_fromBlocks_eq, posSemidef_fromBlocks₂₂_iff hD, ← neg_schur₂₂_eq hD]
end SchurComplement

section LoewnerBlockAndInverse
variable {m n : Type*}
theorem posSemidef_fromBlocks_of_ge [Finite n] {A B C : Matrix n n ℝ}
    (hAB : (A - B).PosSemidef) (hCB : (C - B).PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A B B C).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have h1 : fromBlocks B B B B = fromRows (1 : Matrix n n ℝ) 1 * B * (fromRows 1 1)ᵀ := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have h2 : fromBlocks (A - B) 0 0 (C - B) =
      fromRows (1 : Matrix n n ℝ) 0 * (A - B) * (fromRows 1 0)ᵀ +
      fromRows (0 : Matrix n n ℝ) 1 * (C - B) * (fromRows 0 1)ᵀ := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [show fromBlocks A B B C = fromBlocks B B B B + fromBlocks (A - B) 0 0 (C - B) by
    rw [fromBlocks_add]; simp, h1, h2]
  exact (posSemidef_mul_mul_transpose hB _).add
    ((posSemidef_mul_mul_transpose hAB _).add (posSemidef_mul_mul_transpose hCB _))
theorem posSemidef_fromBlocks_transpose_of_ge [Finite n] {A B C : Matrix n n ℝ}
    (hAB : (A - B).PosSemidef) (hCB : (C - B).PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A B Bᵀ C).PosSemidef := by
  rw [(Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq]
  exact posSemidef_fromBlocks_of_ge hAB hCB hB
theorem posDef_fromBlocks_of_gt [Finite n] {A B C : Matrix n n ℝ}
    (hAB : (A - B).PosDef) (hCB : (C - B).PosDef) (hB : B.PosSemidef) :
    (fromBlocks A B B C).PosDef := by
  have := Fintype.ofFinite n
  have h1 : (fromBlocks B B B B).PosSemidef := posSemidef_fromBlocks_of_ge
    (by simpa using PosSemidef.zero) (by simpa using PosSemidef.zero) hB
  have h2 : (fromBlocks (A - B) 0 0 (C - B)).PosDef := by
    refine posDef_iff_isSymm_real.mpr ⟨?_, fun x hx ↦ ?_⟩
    · rw [IsSymm, fromBlocks_transpose, transpose_zero,
        (Matrix.isHermitian_iff_isSymm.mp hAB.isHermitian).eq,
        (Matrix.isHermitian_iff_isSymm.mp hCB.isHermitian).eq]
    · rw [show x ⬝ᵥ (fromBlocks (A - B) 0 0 (C - B) *ᵥ x) =
          (x ∘ Sum.inl) ⬝ᵥ ((A - B) *ᵥ (x ∘ Sum.inl)) +
          (x ∘ Sum.inr) ⬝ᵥ ((C - B) *ᵥ (x ∘ Sum.inr)) by
        nth_rw 1 [← Sum.elim_comp_inl_inr x]; nth_rw 2 [← Sum.elim_comp_inl_inr x]
        simp [fromBlocks_mulVec, dotProduct_block]]
      by_cases hx1 : x ∘ Sum.inl = 0
      · rw [hx1, mulVec_zero, dotProduct_zero, zero_add]
        exact hCB.dotProduct_mulVec_pos
          (fun h0 ↦ hx (by ext (i | j) <;> [exact congrFun hx1 i; exact congrFun h0 j]))
      · exact add_pos_of_pos_of_nonneg (hAB.dotProduct_mulVec_pos hx1)
          (by simpa only [star_trivial] using hCB.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  rw [show fromBlocks A B B C = fromBlocks B B B B + fromBlocks (A - B) 0 0 (C - B) by
    rw [fromBlocks_add]; simp]; exact h2.posSemidef_add h1
theorem posDef_fromBlocks_transpose_of_gt [Finite n] {A B C : Matrix n n ℝ}
    (hAB : (A - B).PosDef) (hCB : (C - B).PosDef) (hB : B.PosSemidef) :
    (fromBlocks A B Bᵀ C).PosDef := by
  rw [(Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq]
  exact posDef_fromBlocks_of_gt hAB hCB hB
/-- Loewner order anti-monotonicity for inverses (`B ⪰ A ↔ A⁻¹ ⪰ B⁻¹`). -/
theorem posSemidef_inv_sub_inv_iff [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (B - A).PosSemidef ↔ (A⁻¹ - B⁻¹).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible; let _ : Invertible A⁻¹ := inferInstance
  let _ : Invertible B := hB.isUnit.invertible
  have h1 := posSemidef_fromBlocks₁₁_iff (B := (1 : Matrix n n ℝ)) (D := B) hA.inv
  have h2 := posSemidef_fromBlocks₂₂_iff (A := A⁻¹) (B := (1 : Matrix n n ℝ)) hB
  simp only [transpose_one, Matrix.mul_one, Matrix.one_mul, inv_inv_of_invertible] at h1 h2
  exact h1.symm.trans h2
/-- Strict Loewner order anti-monotonicity for inverses (`B ≻ A ↔ A⁻¹ ≻ B⁻¹`). -/
theorem posDef_inv_sub_inv_iff [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (B - A).PosDef ↔ (A⁻¹ - B⁻¹).PosDef := by
  let _ : Invertible A := hA.isUnit.invertible
  have h1 := posDef_fromBlocks₁₁_iff (A := A⁻¹) (B := (1 : Matrix n n ℝ)) (D := B)
  have h2 := posDef_fromBlocks₂₂_iff (A := A⁻¹) (B := (1 : Matrix n n ℝ)) (D := B)
  simp only [transpose_one, Matrix.mul_one, Matrix.one_mul, inv_inv_of_invertible, hA.inv, hB,
    true_and] at h1 h2; exact h1.symm.trans h2
theorem posDef_inv_sub_iff_sub_inv [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (A⁻¹ - B).PosDef ↔ (B⁻¹ - A).PosDef := by
  let _ : Invertible A := hA.isUnit.invertible
  simpa only [inv_inv_of_invertible] using posDef_inv_sub_inv_iff hB hA.inv
theorem isUnit_fromBlocks_of_neg_posDef_of_posDef [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {Q : Matrix m m ℝ} {S : Matrix m n ℝ} {R : Matrix n n ℝ}
    (hQ : (-Q).PosDef) (hR : R.PosDef) : IsUnit (fromBlocks Q S Sᵀ R) := by
  let _ : Invertible R := hR.isUnit.invertible; rw [isUnit_fromBlocks_iff_of_invertible₂₂]
  exact isUnit_of_neg_posDef (by
    rw [neg_sub, sub_eq_add_neg, add_comm, invOf_eq_nonsing_inv]
    exact hQ.add_posSemidef (posSemidef_mul_mul_transpose hR.inv.posSemidef S))
private lemma neg_posDef_and_posDef_inv_fwd {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq m'] [DecidableEq n'] {Q' : Matrix m' m' ℝ} {S' : Matrix m' n' ℝ}
    {R' : Matrix n' n' ℝ} (hunit : IsUnit (fromBlocks Q' S' S'ᵀ R'))
    (hQ' : (-Q').PosDef) (hR' : R'.PosDef) :
    (-(fromBlocks Q' S' S'ᵀ R')⁻¹.toBlocks₁₁).PosDef ∧
      (fromBlocks Q' S' S'ᵀ R')⁻¹.toBlocks₂₂.PosDef := by
  let _ : Invertible Q' := (isUnit_of_neg_posDef hQ').invertible
  let _ : Invertible R' := hR'.isUnit.invertible
  let _ : Invertible (fromBlocks Q' S' S'ᵀ R') := hunit.invertible
  have h1 : (-(Q' - S' * ⅟R' * S'ᵀ)).PosDef := by
    rw [neg_sub, sub_eq_add_neg, add_comm, invOf_eq_nonsing_inv]
    exact hQ'.add_posSemidef (posSemidef_mul_mul_transpose hR'.inv.posSemidef S')
  have h2 : (R' - S'ᵀ * ⅟Q' * S').PosDef := by
    rw [invOf_eq_nonsing_inv, sub_eq_add_neg,
      show -(S'ᵀ * Q'⁻¹ * S') = S'ᵀ * (-Q'⁻¹) * S' by simp [Matrix.mul_neg, Matrix.neg_mul]]
    exact hR'.add_posSemidef (posSemidef_transpose_mul_mul (neg_posDef_inv hQ').posSemidef S')
  let _ : Invertible (Q' - S' * ⅟R' * S'ᵀ) := (isUnit_of_neg_posDef h1).invertible
  let _ : Invertible (R' - S'ᵀ * ⅟Q' * S') := h2.isUnit.invertible
  have h22 := invOf_fromBlocks₂₂_eq Q' S' S'ᵀ R'; have h11 := invOf_fromBlocks₁₁_eq Q' S' S'ᵀ R'
  rw [invOf_eq_nonsing_inv] at h22 h11
  exact ⟨by rw [h22, toBlocks_fromBlocks₁₁, invOf_eq_nonsing_inv]; exact neg_posDef_inv h1,
    by rw [h11, toBlocks_fromBlocks₂₂, invOf_eq_nonsing_inv]; exact h2.inv⟩
/-- Sign preservation for diagonal blocks under inversion of a symmetric `2 × 2` block matrix. -/
theorem neg_posDef_and_posDef_inv_iff [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Q : Matrix m m ℝ} {S : Matrix m n ℝ} {R : Matrix n n ℝ}
    (hQs : Q.IsSymm) (hRs : R.IsSymm) (hM : IsUnit (fromBlocks Q S Sᵀ R)) :
    ((-Q).PosDef ∧ R.PosDef) ↔
      (-(fromBlocks Q S Sᵀ R)⁻¹.toBlocks₁₁).PosDef ∧ (fromBlocks Q S Sᵀ R)⁻¹.toBlocks₂₂.PosDef := by
  refine ⟨fun ⟨hQ, hR⟩ ↦ neg_posDef_and_posDef_inv_fwd hM hQ hR, fun ⟨hQinv, hRinv⟩ ↦ ?_⟩
  let M := fromBlocks Q S Sᵀ R
  have hMs : M.IsSymm := by ext (i | i) (j | j) <;> simp [M, hQs.apply, hRs.apply]
  have hSinv : M⁻¹.toBlocks₂₁ = M⁻¹.toBlocks₁₂ᵀ := by
    ext i j; exact hMs.inv.apply (Sum.inl j) (Sum.inr i)
  have hMinv_blk : M⁻¹ =
      fromBlocks M⁻¹.toBlocks₁₁ M⁻¹.toBlocks₁₂ M⁻¹.toBlocks₁₂ᵀ M⁻¹.toBlocks₂₂ := by
    rw [← hSinv, fromBlocks_toBlocks]
  let _ : Invertible M := hM.invertible
  have hres := neg_posDef_and_posDef_inv_fwd (hMinv_blk ▸ isUnit_nonsing_inv_iff.mpr hM) hQinv hRinv
  rwa [show (fromBlocks M⁻¹.toBlocks₁₁ M⁻¹.toBlocks₁₂ M⁻¹.toBlocks₁₂ᵀ M⁻¹.toBlocks₂₂)⁻¹ = M by
    rw [← hMinv_blk, inv_inv_of_invertible]] at hres
end LoewnerBlockAndInverse

section BlockDiagProdAndKronecker
variable {V m n p : Type*}
/-- Product-indexed block-diagonal matrix `blockDiagProd M` on `(V × m) × (V × n)`. -/
@[expose, nolint defsWithUnderscore]
def blockDiagProd {R : Type*} [Zero R] [DecidableEq V] (M : V → Matrix m n R) :
    Matrix (V × m) (V × n) R := Matrix.of fun (i, a) (j, b) ↦ if i = j then M i a b else 0
theorem blockDiagProd_def {R : Type*} [Zero R] [DecidableEq V] (M : V → Matrix m n R) :
    blockDiagProd M = Matrix.of fun (i, a) (j, b) ↦ if i = j then M i a b else 0 := rfl
@[simp, grind =] theorem blockDiagProd_apply {R : Type*} [Zero R] [DecidableEq V]
    (M : V → Matrix m n R) (i j : V) (a : m) (b : n) :
    blockDiagProd M (i, a) (j, b) = if i = j then M i a b else 0 := rfl
theorem blockDiagProd_eq_submatrix_blockDiagonal {R : Type*} [Zero R] [DecidableEq V]
    (M : V → Matrix m n R) :
    blockDiagProd M = (Matrix.blockDiagonal M).submatrix Prod.swap Prod.swap := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiagonal_apply]
@[simp] theorem blockDiagProd_zero {R : Type*} [Zero R] [DecidableEq V] :
    blockDiagProd (0 : V → Matrix m n R) = 0 := by ext ⟨i, a⟩ ⟨j, b⟩; simp
@[simp] theorem blockDiagProd_add {R : Type*} [AddZeroClass R] [DecidableEq V]
    (M N : V → Matrix m n R) : blockDiagProd (M + N) = blockDiagProd M + blockDiagProd N := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
@[simp] theorem blockDiagProd_sub {R : Type*} [AddCommGroup R] [DecidableEq V]
    (M N : V → Matrix m n R) : blockDiagProd (M - N) = blockDiagProd M - blockDiagProd N := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
@[simp] theorem blockDiagProd_neg {R : Type*} [AddGroup R] [DecidableEq V]
    (M : V → Matrix m n R) : blockDiagProd (-M) = -blockDiagProd M := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
@[simp] theorem blockDiagProd_smul {R S : Type*} [Zero R] [SMulZeroClass S R] [DecidableEq V]
    (c : S) (M : V → Matrix m n R) : blockDiagProd (c • M) = c • blockDiagProd M := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
@[simp] theorem blockDiagProd_transpose {R : Type*} [Zero R] [DecidableEq V]
    (M : V → Matrix m n R) : (blockDiagProd M)ᵀ = blockDiagProd fun i ↦ (M i)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h, eq_comm]
@[simp] theorem blockDiagProd_one {R : Type*} [Zero R] [One R] [DecidableEq V] [DecidableEq m] :
    blockDiagProd (1 : V → Matrix m m R) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [Matrix.one_apply, h]
@[simp] theorem blockDiagProd_mul {R : Type*} [Fintype V] [Fintype n] [NonUnitalNonAssocSemiring R]
    [DecidableEq V] (M : V → Matrix m n R) (N : V → Matrix n p R) :
    blockDiagProd (fun i ↦ M i * N i) = blockDiagProd M * blockDiagProd N := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockDiagProd_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i fun k hk ↦ by simp [hk.symm]]
  by_cases h : i = j <;> simp [h]
theorem one_kronecker_eq_blockDiagProd {R : Type*} [MulZeroOneClass R] [DecidableEq V]
    (B : Matrix m n R) : (1 : Matrix V V R) ⊗ₖ B = blockDiagProd (fun _ ↦ B) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
theorem diagonal_kronecker_one_eq_blockDiagProd {R : Type*} [CommRing R] [DecidableEq V]
    [DecidableEq m] (d : V → R) :
    diagonal d ⊗ₖ (1 : Matrix m m R) = blockDiagProd (fun i ↦ d i • (1 : Matrix m m R)) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> by_cases h' : a = b <;> simp [h, h']
private lemma transpose_kronecker {R l' m' : Type*} [Mul R]
    (A : Matrix l' m' R) (B : Matrix m n R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
theorem isSymm_kronecker {R l' : Type*} [Mul R] {A : Matrix l' l' R} {B : Matrix m m R}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  rw [IsSymm, transpose_kronecker, hA.eq, hB.eq]
theorem sub_kronecker {R l' m' : Type*} [Ring R] (A₁ A₂ : Matrix l' m' R) (B : Matrix m n R) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by ext ⟨i, a⟩ ⟨j, b⟩; simp [sub_mul]
theorem isSymm_blockDiagProd_iff [DecidableEq V] {M : V → Matrix m m ℝ} :
    (blockDiagProd M).IsSymm ↔ ∀ i, (M i).IsSymm := by
  simp only [IsSymm, blockDiagProd_transpose]
  refine ⟨fun h i ↦ ext fun a b ↦ by simpa using congrFun₂ h (i, a) (i, b),
    fun h ↦ by congr; ext i a b; exact congrFun₂ (h i) a b⟩
private lemma blockDiagProd_dotProduct_mulVec [Fintype V] [Fintype m] [DecidableEq V]
    (M : V → Matrix m m ℝ) (x : V × m → ℝ) :
    x ⬝ᵥ (blockDiagProd M *ᵥ x) = ∑ i : V, (fun a ↦ x (i, a)) ⬝ᵥ (M i *ᵥ fun a ↦ x (i, a)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagProd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Ne.symm hj]) (by simp)]; simp
theorem posSemidef_blockDiagProd_iff [Finite V] [Finite m] [DecidableEq V]
    {M : V → Matrix m m ℝ} : (blockDiagProd M).PosSemidef ↔ ∀ i, (M i).PosSemidef := by
  have := Fintype.ofFinite V; have := Fintype.ofFinite m; constructor
  · intro h i; convert h.submatrix (fun a : m ↦ (i, a)); ext a b; simp
  · intro hM; refine posSemidef_iff_isSymm_real.mpr ⟨isSymm_blockDiagProd_iff.mpr fun i ↦
      Matrix.isHermitian_iff_isSymm.mp (hM i).isHermitian, fun x ↦ ?_⟩
    rw [blockDiagProd_dotProduct_mulVec]; exact Finset.sum_nonneg fun i _ ↦ by
      simpa only [star_trivial] using (hM i).dotProduct_mulVec_nonneg (fun a ↦ x (i, a))
theorem posDef_blockDiagProd_iff [Finite V] [Finite m] [DecidableEq V]
    {M : V → Matrix m m ℝ} : (blockDiagProd M).PosDef ↔ ∀ i, (M i).PosDef := by
  have := Fintype.ofFinite V; have := Fintype.ofFinite m; constructor
  · intro h i; convert h.submatrix (e := fun a : m ↦ (i, a)) (fun _ _ hab ↦ by simpa using hab)
    ext a b; simp
  · intro hM; refine posDef_iff_isSymm_real.mpr ⟨isSymm_blockDiagProd_iff.mpr fun i ↦
      Matrix.isHermitian_iff_isSymm.mp (hM i).isHermitian, fun x hx ↦ ?_⟩
    obtain ⟨⟨i₀, a₀⟩, hi₀⟩ := Function.ne_iff.mp hx; rw [blockDiagProd_dotProduct_mulVec]
    exact Finset.sum_pos' (fun i _ ↦ by
      simpa only [star_trivial] using (hM i).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ _, by simpa only [star_trivial] using
        (hM i₀).dotProduct_mulVec_pos (fun h0 ↦ hi₀ (congrFun h0 a₀))⟩
theorem isUnit_blockDiagProd_iff [Fintype V] [Fintype m] [DecidableEq V] [DecidableEq m]
    (M : V → Matrix m m ℝ) : IsUnit (blockDiagProd M) ↔ ∀ i, IsUnit (M i) := by
  simp only [isUnit_iff_isUnit_det, blockDiagProd_eq_submatrix_blockDiagonal]
  rw [show (Matrix.blockDiagonal M).submatrix Prod.swap Prod.swap =
      Matrix.reindex (Equiv.prodComm m V) (Equiv.prodComm m V) (Matrix.blockDiagonal M) from rfl,
    det_reindex_self, det_blockDiagonal, IsUnit.prod_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩
theorem blockDiagProd_inv_of_isUnit [Fintype V] [Fintype m] [DecidableEq V] [DecidableEq m]
    {M : V → Matrix m m ℝ} (hM : ∀ i, IsUnit (M i)) :
    (blockDiagProd M)⁻¹ = blockDiagProd (fun i ↦ (M i)⁻¹) := by
  refine inv_eq_right_inv ?_; rw [← blockDiagProd_mul]
  rw [show (fun i ↦ M i * (M i)⁻¹) = 1 from funext fun i ↦
    mul_nonsing_inv (M i) ((isUnit_iff_isUnit_det _).mp (hM i)), blockDiagProd_one]
theorem fromBlocks_blockDiagProd_inv [Fintype V] [Fintype m] [Fintype p]
    [DecidableEq V] [DecidableEq m] [DecidableEq p]
    {Q : V → Matrix p p ℝ} {S : V → Matrix p m ℝ} {R : V → Matrix m m ℝ}
    {𝒬 : V → Matrix p p ℝ} {𝒮 : V → Matrix p m ℝ} {ℛ : V → Matrix m m ℝ}
    (hinv : ∀ i, fromBlocks (Q i) (S i) (S i)ᵀ (R i) *
      fromBlocks (𝒬 i) (𝒮 i) (𝒮 i)ᵀ (ℛ i) = 1) :
    IsUnit (fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R)) ∧
      (fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R))⁻¹ =
        fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) := by
  have hmul : fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) = 1 := by
    rw [blockDiagProd_transpose, blockDiagProd_transpose, fromBlocks_multiply,
      ← blockDiagProd_mul, ← blockDiagProd_mul, ← blockDiagProd_mul, ← blockDiagProd_mul,
      ← blockDiagProd_mul, ← blockDiagProd_mul, ← blockDiagProd_mul, ← blockDiagProd_mul,
      ← blockDiagProd_add, ← blockDiagProd_add, ← blockDiagProd_add, ← blockDiagProd_add,
      ← fromBlocks_one]
    congr 1 <;> (ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> [subst hij; simp [hij]])
    · simpa [fromBlocks_multiply, Pi.add_apply, Matrix.one_apply] using
        congrFun₂ (hinv i) (Sum.inl a) (Sum.inl b)
    · simpa [fromBlocks_multiply, Pi.add_apply, Matrix.one_apply] using
        congrFun₂ (hinv i) (Sum.inl a) (Sum.inr b)
    · simpa [fromBlocks_multiply, Pi.add_apply, Matrix.one_apply] using
        congrFun₂ (hinv i) (Sum.inr a) (Sum.inl b)
    · simpa [fromBlocks_multiply, Pi.add_apply, Matrix.one_apply] using
        congrFun₂ (hinv i) (Sum.inr a) (Sum.inr b)
  exact ⟨isUnit_iff_exists_inv.mpr ⟨_, hmul⟩, inv_eq_right_inv hmul⟩
theorem posSemidef_kronecker_one [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : (A ⊗ₖ (1 : Matrix m m ℝ)).PosSemidef := hA.kronecker PosSemidef.one
theorem posDef_kronecker_one [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.PosDef) : (A ⊗ₖ (1 : Matrix m m ℝ)).PosDef := hA.kronecker PosDef.one
theorem inv_kronecker_one [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    IsUnit (A ⊗ₖ (1 : Matrix m m ℝ)) ∧ (A ⊗ₖ (1 : Matrix m m ℝ))⁻¹ = A⁻¹ ⊗ₖ (1 : Matrix m m ℝ) := by
  have hmul : (A ⊗ₖ (1 : Matrix m m ℝ)) * (A⁻¹ ⊗ₖ (1 : Matrix m m ℝ)) = 1 := by
    rw [← mul_kronecker_mul, Matrix.mul_one,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA), one_kronecker_one]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨_, hmul⟩, inv_eq_right_inv hmul⟩
theorem pinv_kronecker_one [Fintype m] [Fintype n] [Fintype p] [DecidableEq m]
    (A : Matrix n p ℝ) : (A ⊗ₖ (1 : Matrix m m ℝ)).pinv = A.pinv ⊗ₖ (1 : Matrix m m ℝ) := by
  have hA := isMoorePenroseInverse_pinv A
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hA.1]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hA.2.1]
  · rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.isHermitian_iff_isSymm]
    exact isSymm_kronecker (Matrix.isHermitian_iff_isSymm.mp hA.2.2.1) isSymm_one
  · rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.isHermitian_iff_isSymm]
    exact isSymm_kronecker (Matrix.isHermitian_iff_isSymm.mp hA.2.2.2) isSymm_one
end BlockDiagProdAndKronecker

/-! ### 2. Matrix Inertia, Haynsworth's Theorem, Eigenvalues, and Dualization -/

section InertiaAndEigenvalues
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
/-- Inertia triple `(n_neg, n_zero, n_pos)` of a real symmetric matrix. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matrixInertia [DecidableEq n] (A : Matrix n n ℝ) : ℕ × ℕ × ℕ :=
  (_root_.sigNeg A.toQuadraticForm',
    Fintype.card n - _root_.sigNeg A.toQuadraticForm' - _root_.sigPos A.toQuadraticForm',
    _root_.sigPos A.toQuadraticForm')
theorem matrixInertia_def [DecidableEq n] (A : Matrix n n ℝ) :
    matrixInertia A = (_root_.sigNeg A.toQuadraticForm',
      Fintype.card n - _root_.sigNeg A.toQuadraticForm' - _root_.sigPos A.toQuadraticForm',
      _root_.sigPos A.toQuadraticForm') := rfl
private lemma sigNeg_add_sigPos_le {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    _root_.sigNeg A.toQuadraticForm' + _root_.sigPos A.toQuadraticForm' ≤ Fintype.card α := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')
  rw [Module.finrank_fintype_fun_eq_card] at h; omega
theorem matrixInertia_sum_eq_card [DecidableEq n] (A : Matrix n n ℝ) :
    (matrixInertia A).1 + (matrixInertia A).2.1 + (matrixInertia A).2.2 = Fintype.card n := by
  have hle := sigNeg_add_sigPos_le A; rw [matrixInertia_def]; dsimp only; omega
theorem matrixInertia_eq_count_eigenvalues [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    let eigs := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
    matrixInertia A = ((Finset.univ.filter fun i ↦ eigs i < 0).card,
      (Finset.univ.filter fun i ↦ eigs i = 0).card,
      (Finset.univ.filter fun i ↦ 0 < eigs i).card) := by
  intro eigs; let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hU : IsUnit U.det := (isUnit_iff_isUnit_det U).mp
    (isUnit_iff_exists_inv.mpr ⟨star U, Unitary.coe_mul_star_self _⟩)
  have hequiv : A.toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares ℝ eigs) := by
    rw [show A = U * diagonal eigs * Uᵀ by simpa [U, eigs, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using hH.spectral_theorem, ← Matrix.toQuadraticForm'_diagonal]
    exact ⟨Matrix.isometryEquivCongr hU (diagonal eigs)⟩
  have hpos : _root_.sigPos A.toQuadraticForm' = (Finset.univ.filter fun i ↦ 0 < eigs i).card := by
    rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv, Set.ncard_eq_toFinset_card']
    congr 1; ext i; simp
  have hneg : _root_.sigNeg A.toQuadraticForm' = (Finset.univ.filter fun i ↦ eigs i < 0).card := by
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv, Set.ncard_eq_toFinset_card']
    congr 1; ext i; simp
  have hpart : (Finset.univ.filter fun i ↦ eigs i < 0).card +
      (Finset.univ.filter fun i ↦ eigs i = 0).card +
      (Finset.univ.filter fun i ↦ 0 < eigs i).card = Fintype.card n := by
    have hd1 : Disjoint (Finset.univ.filter fun i ↦ eigs i < 0)
        (Finset.univ.filter fun i ↦ eigs i = 0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
    have hd2 : Disjoint ((Finset.univ.filter fun i ↦ eigs i < 0) ∪
        (Finset.univ.filter fun i ↦ eigs i = 0)) (Finset.univ.filter fun i ↦ 0 < eigs i) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, hlt⟩ | ⟨_, heq⟩ <;> linarith [h2.2]
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      show (Finset.univ.filter fun i ↦ eigs i < 0) ∪ (Finset.univ.filter fun i ↦ eigs i = 0) ∪
        (Finset.univ.filter fun i ↦ 0 < eigs i) = Finset.univ from Finset.eq_univ_iff_forall.mpr
        fun i ↦ by rcases lt_trichotomy (eigs i) 0 with h | h | h <;> simp [h], Finset.card_univ]
  have hle := sigNeg_add_sigPos_le A; rw [hneg, hpos] at hle
  rw [matrixInertia_def, hneg, hpos]; refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
theorem matrixInertia_congr [DecidableEq n] {P A : Matrix n n ℝ} (hP : IsUnit P.det) :
    matrixInertia (P * A * Pᵀ) = matrixInertia A := by
  have heq : (P * A * Pᵀ).toQuadraticForm'.Equivalent A.toQuadraticForm' :=
    ⟨Matrix.isometryEquivCongr hP A⟩
  rw [matrixInertia_def, matrixInertia_def, heq.sigNeg_eq, heq.sigPos_eq]
theorem matrixInertia_submatrix_equiv [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    (A : Matrix n n ℝ) : matrixInertia (A.submatrix e e) = matrixInertia A := by
  have heq : (Matrix.reindex e.symm e.symm A).toQuadraticForm'.Equivalent A.toQuadraticForm' :=
    ⟨Matrix.isometryEquivReindex e.symm A⟩
  rw [matrixInertia_def, matrixInertia_def, Fintype.card_congr e,
    (by simpa using heq : (A.submatrix e e).toQuadraticForm'.Equivalent _).sigNeg_eq,
    (by simpa using heq : (A.submatrix e e).toQuadraticForm'.Equivalent _).sigPos_eq]
theorem matrixInertia_fromBlocks_zero [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) : matrixInertia (fromBlocks A 0 0 D) =
      ((matrixInertia A).1 + (matrixInertia D).1, (matrixInertia A).2.1 + (matrixInertia D).2.1,
        (matrixInertia A).2.2 + (matrixInertia D).2.2) := by
  have heq : (fromBlocks A 0 0 D).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod D.toQuadraticForm') := ⟨Matrix.isometryEquivFromBlocks A D⟩
  have hp := heq.sigPos_eq; rw [QuadraticForm.sigPos_prod] at hp
  have hn := heq.sigNeg_eq; rw [QuadraticForm.sigNeg_prod] at hn
  have hA := sigNeg_add_sigPos_le A; have hD := sigNeg_add_sigPos_le D
  have hF := sigNeg_add_sigPos_le (fromBlocks A 0 0 D); rw [Fintype.card_sum, hp, hn] at hF
  simp only [matrixInertia_def, hp, hn, Fintype.card_sum]
  refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
theorem matrixInertia_neg [DecidableEq n] (A : Matrix n n ℝ) :
    matrixInertia (-A) = ((matrixInertia A).2.2, (matrixInertia A).2.1, (matrixInertia A).1) := by
  have hA := sigNeg_add_sigPos_le A
  simp only [matrixInertia_def, Matrix.toQuadraticForm'_neg, sigNeg_neg, sigPos_neg]
  refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
theorem matrixInertia_inv [DecidableEq n] {A : Matrix n n ℝ} (hAs : A.IsSymm) (hAu : IsUnit A) :
    matrixInertia A⁻¹ = matrixInertia A := by
  have hAinv_u : IsUnit A⁻¹.det := (isUnit_iff_isUnit_det _).mp (isUnit_nonsing_inv_iff.mpr hAu)
  rw [show A⁻¹ = A⁻¹ * A * (A⁻¹)ᵀ by rw [hAs.inv.eq, Matrix.mul_assoc,
    mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hAu), Matrix.mul_one],
    matrixInertia_congr hAinv_u]
/-- Haynsworth inertia additivity formula with respect to an invertible top-left block `A`. -/
theorem haynsworth_inertia₁₁ [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) (hAs : A.IsSymm) (hAu : IsUnit A) : matrixInertia (fromBlocks A B Bᵀ D) =
      ((matrixInertia A).1 + (matrixInertia (D - Bᵀ * A⁻¹ * B)).1,
        (matrixInertia A).2.1 + (matrixInertia (D - Bᵀ * A⁻¹ * B)).2.1,
        (matrixInertia A).2.2 + (matrixInertia (D - Bᵀ * A⁻¹ * B)).2.2) := by
  let _ : Invertible A := hAu.invertible
  let L : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 0 (Bᵀ * ⅟A) 1
  rw [show fromBlocks A B Bᵀ D = L * fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B) * Lᵀ by
    rw [show Lᵀ = fromBlocks 1 (⅟A * B) 0 1 by simp only [L, fromBlocks_transpose, transpose_one,
      transpose_zero, transpose_mul, transpose_transpose, invOf_eq_nonsing_inv, hAs.inv.eq],
      ← invOf_eq_nonsing_inv]; exact fromBlocks_eq_of_invertible₁₁ A B Bᵀ D,
    matrixInertia_congr (by rw [det_fromBlocks_zero₁₂, det_one, det_one, mul_one]
                            exact isUnit_one), matrixInertia_fromBlocks_zero]
/-- Haynsworth inertia additivity formula with respect to an invertible bottom-right block `D`. -/
theorem haynsworth_inertia₂₂ [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    {D : Matrix n n ℝ} (hDs : D.IsSymm) (hDu : IsUnit D) : matrixInertia (fromBlocks A B Bᵀ D) =
      ((matrixInertia (A - B * D⁻¹ * Bᵀ)).1 + (matrixInertia D).1,
        (matrixInertia (A - B * D⁻¹ * Bᵀ)).2.1 + (matrixInertia D).2.1,
        (matrixInertia (A - B * D⁻¹ * Bᵀ)).2.2 + (matrixInertia D).2.2) := by
  rw [← matrixInertia_submatrix_equiv (Equiv.sumComm n m), show (fromBlocks A B Bᵀ D).submatrix
      (Equiv.sumComm n m) (Equiv.sumComm n m) = fromBlocks D Bᵀ (Bᵀ)ᵀ A by
    rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap, transpose_transpose],
    haynsworth_inertia₁₁ Bᵀ A hDs hDu, transpose_transpose]
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))
theorem posDef_iff_matrixInertia [DecidableEq n] {A : Matrix n n ℝ} :
    A.PosDef ↔ A.IsSymm ∧ matrixInertia A = (0, 0, Fintype.card n) := by
  constructor
  · intro hA; have hAs := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have heig := (Matrix.isHermitian_iff_isSymm.mpr hAs).posDef_iff_eigenvalues_pos.mp hA
    rw [matrixInertia_eq_count_eigenvalues hAs]
    exact ⟨hAs, by simp [Finset.filter_eq_empty_iff.mpr fun i _ ↦ (heig i).not_gt,
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ (heig i).ne',
      Finset.filter_eq_self.mpr fun i _ ↦ heig i]⟩
  · rintro ⟨hAs, hin⟩
    have hgt : (Finset.univ.filter fun i ↦
        0 < (Matrix.isHermitian_iff_isSymm.mpr hAs).eigenvalues i).card = Fintype.card n := by
      simpa using congrArg (fun t ↦ t.2.2) ((matrixInertia_eq_count_eigenvalues hAs).symm.trans hin)
    exact (Matrix.isHermitian_iff_isSymm.mpr hAs).posDef_iff_eigenvalues_pos.mpr fun i ↦ by
      have hi := Finset.mem_univ i
      rw [← Finset.eq_univ_of_card _ hgt, Finset.mem_filter] at hi; exact hi.2
theorem neg_posDef_iff_matrixInertia [DecidableEq n] {A : Matrix n n ℝ} :
    (-A).PosDef ↔ A.IsSymm ∧ matrixInertia A = (Fintype.card n, 0, 0) := by
  rw [posDef_iff_matrixInertia, matrixInertia_neg,
    show (-A).IsSymm ↔ A.IsSymm from by simp [IsSymm, transpose_neg]]
  exact ⟨fun ⟨hAs, h⟩ ↦ ⟨hAs, Prod.ext (congrArg (fun t ↦ t.2.2) h)
    (Prod.ext (congrArg (fun t ↦ t.2.1) h) (congrArg Prod.fst h))⟩,
    fun ⟨hAs, h⟩ ↦ ⟨hAs, by rw [h]⟩⟩
theorem posSemidef_iff_matrixInertia [DecidableEq n] {A : Matrix n n ℝ} :
    A.PosSemidef ↔ A.IsSymm ∧ (matrixInertia A).1 = 0 := by
  constructor
  · intro hA; have hAs := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    rw [matrixInertia_eq_count_eigenvalues hAs]
    exact ⟨hAs, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦
      (hA.eigenvalues_nonneg i).not_gt)⟩
  · rintro ⟨hAs, h0⟩; rw [matrixInertia_eq_count_eigenvalues hAs] at h0
    exact (Matrix.isHermitian_iff_isSymm.mpr hAs).posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
      not_lt.mp (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0) (Finset.mem_univ i))
theorem isUnit_iff_matrixInertia [DecidableEq n] {A : Matrix n n ℝ} (hAs : A.IsSymm) :
    IsUnit A ↔ (matrixInertia A).2.1 = 0 := by
  rw [matrixInertia_eq_count_eigenvalues hAs, isUnit_iff_isUnit_det]
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hAs
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hU : IsUnit U.det := (isUnit_iff_isUnit_det U).mp
    (isUnit_iff_exists_inv.mpr ⟨star U, Unitary.coe_mul_star_self _⟩)
  have hUh : IsUnit (star U).det := by
    simpa [Matrix.star_eq_conjTranspose, det_conjTranspose] using hU
  rw [show A.det = U.det * (diagonal hH.eigenvalues).det * (star U).det by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hs
    conv_lhs => rw [hs]
    simp [U, det_mul], IsUnit.mul_iff, IsUnit.mul_iff, and_iff_left hUh, and_iff_right hU,
    det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
/-- Eigenvalues of a real Hermitian matrix sorted in nondecreasing order. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ascEigenvalues [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : ℝ := hA.eigenvalues₀ i.rev
theorem ascEigenvalues_def [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : ascEigenvalues hA i = hA.eigenvalues₀ i.rev := rfl
theorem ascEigenvalues_mono [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Monotone (ascEigenvalues hA) := fun _ _ hij ↦ hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)
/-- Minimum eigenvalue of a nonempty real Hermitian matrix. -/
@[expose, nolint defsWithUnderscore]
noncomputable def minEigenvalue [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : ℝ := ascEigenvalues hA ⟨0, Fintype.card_pos⟩
theorem minEigenvalue_def [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    minEigenvalue hA = ascEigenvalues hA ⟨0, Fintype.card_pos⟩ := rfl
/-- Maximum eigenvalue of a nonempty real Hermitian matrix. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxEigenvalue [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : ℝ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
theorem maxEigenvalue_def [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    maxEigenvalue hA = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl
theorem minEigenvalue_le_eigenvalues_le_maxEigenvalue [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    minEigenvalue hA ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ maxEigenvalue hA := by
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i
  have hk : hA.eigenvalues i = hA.eigenvalues₀ k := by simp [k, IsHermitian.eigenvalues]
  rw [hk, minEigenvalue_def, ascEigenvalues_def, maxEigenvalue_def]
  have hrev0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by ext; simp [Fin.val_rev]
  rw [hrev0]; exact ⟨hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.isLt),
    hA.eigenvalues₀_antitone (Fin.zero_le k)⟩
theorem smul_one_le_and_le_smul_one_of_isHermitian [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A - minEigenvalue hA • (1 : Matrix n n ℝ)).PosSemidef ∧
      (maxEigenvalue hA • (1 : Matrix n n ℝ) - A).PosSemidef := by
  have hspec : A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal hA.eigenvalues) := by
    simpa [RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hid (c : ℝ) : c • (1 : Matrix n n ℝ) =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal fun _ ↦ c) := by
    rw [show diagonal (fun _ : n ↦ c) = c • (1 : Matrix n n ℝ) by
      ext i j; simp [diagonal_apply, Matrix.one_apply], map_smul, map_one]
  have hunit : IsUnit (hA.eigenvectorUnitary : Matrix n n ℝ) :=
    isUnit_iff_exists_inv.mpr ⟨star _, Unitary.coe_mul_star_self _⟩
  constructor
  · rw [show A - minEigenvalue hA • (1 : Matrix n n ℝ) =
        Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
          (diagonal fun i ↦ hA.eigenvalues i - minEigenvalue hA) by
      nth_rw 1 [hspec]; rw [hid, ← map_sub, diagonal_sub],
      Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    exact hunit.posSemidef_star_right_conjugate_iff.mpr (posSemidef_diagonal_iff.mpr fun i ↦
      sub_nonneg.mpr (minEigenvalue_le_eigenvalues_le_maxEigenvalue hA i).1)
  · rw [show maxEigenvalue hA • (1 : Matrix n n ℝ) - A =
        Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
          (diagonal fun i ↦ maxEigenvalue hA - hA.eigenvalues i) by
      nth_rw 1 [hid]; conv_lhs => arg 2; rw [hspec]
      rw [← map_sub, diagonal_sub], Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    exact hunit.posSemidef_star_right_conjugate_iff.mpr (posSemidef_diagonal_iff.mpr fun i ↦
      sub_nonneg.mpr (minEigenvalue_le_eigenvalues_le_maxEigenvalue hA i).2)
theorem posSemidef_sub_of_maxEigenvalue_le_minEigenvalue [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : maxEigenvalue hA ≤ minEigenvalue hB) : (B - A).PosSemidef := by
  obtain ⟨-, hAmax⟩ := smul_one_le_and_le_smul_one_of_isHermitian hA
  obtain ⟨hBmin, -⟩ := smul_one_le_and_le_smul_one_of_isHermitian hB
  exact posSemidef_sub_trans hAmax (posSemidef_sub_trans (by
    rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr hle)) hBmin)
theorem posDef_sub_of_maxEigenvalue_lt_minEigenvalue [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hlt : maxEigenvalue hA < minEigenvalue hB) : (B - A).PosDef := by
  obtain ⟨-, hAmax⟩ := smul_one_le_and_le_smul_one_of_isHermitian hA
  obtain ⟨hBmin, -⟩ := smul_one_le_and_le_smul_one_of_isHermitian hB
  exact posSemidef_sub_posDef_trans hAmax (posDef_sub_posSemidef_trans (by
    rw [← sub_smul]; exact PosDef.one.smul (sub_pos.mpr hlt)) hBmin)
end InertiaAndEigenvalues

section DualizationLemma
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
omit [DecidableEq p] in
theorem fromRows_one_transpose_mul_fromBlocks
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C : Matrix p p ℝ) (M : Matrix p n ℝ) :
    (fromRows (1 : Matrix n n ℝ) M)ᵀ * fromBlocks A B Bᵀ C * fromRows (1 : Matrix n n ℝ) M =
      A + B * M + Mᵀ * Bᵀ + Mᵀ * C * M := by
  rw [transpose_fromRows, transpose_one, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]; abel
omit [DecidableEq n] in
theorem fromRows_neg_transpose_one_mul_fromBlocks
    (𝒜 : Matrix n n ℝ) (ℬ : Matrix n p ℝ) (𝒞 : Matrix p p ℝ) (M : Matrix p n ℝ) :
    (fromRows (-Mᵀ) (1 : Matrix p p ℝ))ᵀ * fromBlocks 𝒜 ℬ ℬᵀ 𝒞 *
        fromRows (-Mᵀ) (1 : Matrix p p ℝ) = M * 𝒜 * Mᵀ - M * ℬ - ℬᵀ * Mᵀ + 𝒞 := by
  rw [transpose_fromRows, transpose_neg, transpose_transpose, transpose_one,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul,
    Matrix.mul_assoc]; abel
private lemma dualization_quad_decomp
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hP_symm : (fromBlocks A B Bᵀ C).IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C))
    (M : Matrix p n ℝ) (y : n ⊕ p → ℝ) :
    let P := fromBlocks A B Bᵀ C; let E₁ := fromRows (1 : Matrix n n ℝ) M
    let x := P⁻¹ *ᵥ y; let x₁ := x ∘ Sum.inl; let x₂ := x ∘ Sum.inr - M *ᵥ x₁
    x = E₁ *ᵥ x₁ + Sum.elim (0 : n → ℝ) x₂ ∧
      ((∀ u, (E₁ *ᵥ u) ⬝ᵥ y = 0) →
        y ⬝ᵥ (P⁻¹ *ᵥ y) = x₁ ⬝ᵥ (-(E₁ᵀ * P * E₁) *ᵥ x₁) + x₂ ⬝ᵥ (C *ᵥ x₂)) ∧
      ((∀ v, (Sum.elim (0 : n → ℝ) v) ⬝ᵥ y = 0) →
        -(y ⬝ᵥ (P⁻¹ *ᵥ y)) = x₁ ⬝ᵥ (-(E₁ᵀ * P * E₁) *ᵥ x₁) + x₂ ⬝ᵥ (C *ᵥ x₂)) := by
  intro P E₁ x x₁ x₂
  have hx : x = E₁ *ᵥ x₁ + Sum.elim (0 : n → ℝ) x₂ := by ext (i | j) <;> simp [E₁, x₁, x₂]
  have hPx : P *ᵥ x = y := by
    rw [show x = P⁻¹ *ᵥ y from rfl, mulVec_mulVec,
      mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP_unit), one_mulVec]
  have hW : (Sum.elim (0 : n → ℝ) x₂) ⬝ᵥ (P *ᵥ Sum.elim (0 : n → ℝ) x₂) = x₂ ⬝ᵥ (C *ᵥ x₂) := by
    simp [P, fromBlocks_mulVec, dotProduct_block]
  have hV : (E₁ *ᵥ x₁) ⬝ᵥ (P *ᵥ (E₁ *ᵥ x₁)) = x₁ ⬝ᵥ ((E₁ᵀ * P * E₁) *ᵥ x₁) := by
    symm
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hsym : (Sum.elim (0 : n → ℝ) x₂) ⬝ᵥ (P *ᵥ (E₁ *ᵥ x₁)) =
      (E₁ *ᵥ x₁) ⬝ᵥ (P *ᵥ Sum.elim (0 : n → ℝ) x₂) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP_symm.eq, dotProduct_comm]
  have hxy : y ⬝ᵥ (P⁻¹ *ᵥ y) = x ⬝ᵥ (P *ᵥ x) := by
    conv_lhs => arg 1; rw [← hPx]
    exact dotProduct_comm (P *ᵥ x) x
  refine ⟨hx, fun hV0 ↦ ?_, fun hW0 ↦ ?_⟩
  · have h0 := hV0 x₁; rw [← hPx, hx, mulVec_add, dotProduct_add] at h0
    rw [hxy]; nth_rw 1 2 [hx]; rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym,
      show (E₁ *ᵥ x₁) ⬝ᵥ (P *ᵥ Sum.elim (0 : n → ℝ) x₂) = -((E₁ *ᵥ x₁) ⬝ᵥ (P *ᵥ (E₁ *ᵥ x₁))) by
        linarith, hV, hW, neg_mulVec, dotProduct_neg]; ring
  · have h0 := hW0 x₂; rw [← hPx, hx, mulVec_add, dotProduct_add] at h0
    rw [hxy]; nth_rw 1 2 [hx]; rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      ← hsym, show (Sum.elim (0 : n → ℝ) x₂) ⬝ᵥ (P *ᵥ (E₁ *ᵥ x₁)) =
        -((Sum.elim (0 : n → ℝ) x₂) ⬝ᵥ (P *ᵥ Sum.elim (0 : n → ℝ) x₂)) by linarith,
      hV, hW, neg_mulVec, dotProduct_neg]; ring
private lemma dualization_orthog_rhs {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hP_symm : (fromBlocks A B Bᵀ C).IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C))
    (M : Matrix p n ℝ) (yd : p → ℝ) :
    let P := fromBlocks A B Bᵀ C; let E₁ := fromRows (1 : Matrix n n ℝ) M
    let E₂ := fromRows (-Mᵀ) (1 : Matrix p p ℝ); let x := P⁻¹ *ᵥ (E₂ *ᵥ yd)
    let x₁ := x ∘ Sum.inl; let x₂ := x ∘ Sum.inr - M *ᵥ x₁
    E₁ᵀ * E₂ = 0 ∧ (E₂ᵀ * P⁻¹ * E₂).IsSymm ∧ x = E₁ *ᵥ x₁ + Sum.elim (0 : n → ℝ) x₂ ∧
      yd ⬝ᵥ ((E₂ᵀ * P⁻¹ * E₂) *ᵥ yd) =
        x₁ ⬝ᵥ (-(E₁ᵀ * P * E₁) *ᵥ x₁) + x₂ ⬝ᵥ (C *ᵥ x₂) := by
  intro P E₁ E₂ x x₁ x₂
  have hE12 : E₁ᵀ * E₂ = 0 := by
    dsimp only [E₁, E₂]; rw [transpose_fromRows, transpose_one, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one, neg_add_cancel]
  have hE2s : (E₂ᵀ * P⁻¹ * E₂).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP_symm.inv.eq, Matrix.mul_assoc]
  have hV0 : ∀ u, (E₁ *ᵥ u) ⬝ᵥ (E₂ *ᵥ yd) = 0 := fun u ↦ by
    rw [← vecMul_transpose E₁ u, ← dotProduct_mulVec, mulVec_mulVec, hE12, zero_mulVec,
      dotProduct_zero]
  obtain ⟨hx, hq, -⟩ := dualization_quad_decomp hP_symm hP_unit M (E₂ *ᵥ yd)
  have hquad : yd ⬝ᵥ ((E₂ᵀ * P⁻¹ * E₂) *ᵥ yd) = (E₂ *ᵥ yd) ⬝ᵥ (P⁻¹ *ᵥ (E₂ *ᵥ yd)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact ⟨hE12, hE2s, hx, hquad.trans (hq hV0)⟩
private lemma dualization_nonstrict_fwd {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C)) (M : Matrix p n ℝ)
    (hL : (-((fromRows (1 : Matrix n n ℝ) M)ᵀ * fromBlocks A B Bᵀ C *
        fromRows (1 : Matrix n n ℝ) M)).PosSemidef ∧ C.PosSemidef) :
    ((fromRows (-Mᵀ) (1 : Matrix p p ℝ))ᵀ * (fromBlocks A B Bᵀ C)⁻¹ *
        fromRows (-Mᵀ) (1 : Matrix p p ℝ)).PosSemidef ∧
      (-(fromBlocks A B Bᵀ C)⁻¹.toBlocks₁₁).PosSemidef := by
  let P := fromBlocks A B Bᵀ C
  have hPs : P.IsSymm := by ext (i | i) (j | j) <;> simp [P, hA.apply, hC.apply]
  have htop_s : (-(P⁻¹.toBlocks₁₁)).IsSymm := by
    rw [IsSymm, transpose_neg]; congr 1; ext i j; exact hPs.inv.apply (Sum.inl i) (Sum.inl j)
  refine ⟨posSemidef_iff_isSymm_real.mpr ⟨(dualization_orthog_rhs hPs hP_unit M 0).2.1,
    fun yd ↦ ?_⟩, posSemidef_iff_isSymm_real.mpr ⟨htop_s, fun yp ↦ ?_⟩⟩
  · rw [(dualization_orthog_rhs hPs hP_unit M yd).2.2.2]
    exact add_nonneg (by simpa only [star_trivial] using hL.1.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hL.2.dotProduct_mulVec_nonneg _)
  · obtain ⟨-, -, hq⟩ := dualization_quad_decomp hPs hP_unit M (Sum.elim yp (0 : p → ℝ))
    rw [show yp ⬝ᵥ (-(P⁻¹.toBlocks₁₁) *ᵥ yp) =
        -(Sum.elim yp (0 : p → ℝ) ⬝ᵥ (P⁻¹ *ᵥ Sum.elim yp (0 : p → ℝ))) by
      rw [neg_mulVec, dotProduct_neg]; congr 1
      nth_rw 2 [← fromBlocks_toBlocks P⁻¹]; simp [fromBlocks_mulVec, dotProduct_block],
      hq fun _ ↦ by simp [dotProduct_block]]
    exact add_nonneg (by simpa only [star_trivial] using hL.1.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hL.2.dotProduct_mulVec_nonneg _)
private lemma dualization_strict_fwd {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C)) (M : Matrix p n ℝ)
    (hL : (-((fromRows (1 : Matrix n n ℝ) M)ᵀ * fromBlocks A B Bᵀ C *
        fromRows (1 : Matrix n n ℝ) M)).PosDef ∧ C.PosSemidef) :
    ((fromRows (-Mᵀ) (1 : Matrix p p ℝ))ᵀ * (fromBlocks A B Bᵀ C)⁻¹ *
        fromRows (-Mᵀ) (1 : Matrix p p ℝ)).PosDef ∧
      (-(fromBlocks A B Bᵀ C)⁻¹.toBlocks₁₁).PosSemidef := by
  let P := fromBlocks A B Bᵀ C
  let E₁ := fromRows (1 : Matrix n n ℝ) M; let E₂ := fromRows (-Mᵀ) (1 : Matrix p p ℝ)
  have hPs : P.IsSymm := by ext (i | i) (j | j) <;> simp [P, hA.apply, hC.apply]
  refine ⟨posDef_iff_isSymm_real.mpr ⟨(dualization_orthog_rhs hPs hP_unit M 0).2.1,
    fun yd hyd ↦ ?_⟩, (dualization_nonstrict_fwd hA hC hP_unit M ⟨hL.1.posSemidef, hL.2⟩).2⟩
  obtain ⟨hE12, -, hx, hq⟩ := dualization_orthog_rhs hPs hP_unit M yd; rw [hq]
  set x := P⁻¹ *ᵥ (E₂ *ᵥ yd); set x₁ := x ∘ Sum.inl; set x₂ := x ∘ Sum.inr - M *ᵥ x₁
  have h1 : 0 ≤ x₁ ⬝ᵥ (-(E₁ᵀ * P * E₁) *ᵥ x₁) := by
    simpa only [star_trivial] using hL.1.posSemidef.dotProduct_mulVec_nonneg x₁
  have h2 : 0 ≤ x₂ ⬝ᵥ (C *ᵥ x₂) := by
    simpa only [star_trivial] using hL.2.dotProduct_mulVec_nonneg x₂
  refine lt_of_le_of_ne (add_nonneg h1 h2) (fun heq ↦ ?_)
  have h10 : x₁ ⬝ᵥ (-(E₁ᵀ * P * E₁) *ᵥ x₁) = 0 := by linarith
  have hx₁ : x₁ = 0 := by by_contra hx₁0; exact (hL.1.dotProduct_mulVec_pos hx₁0).ne' h10
  have hCx₂ : C *ᵥ x₂ = 0 := hL.2.dotProduct_mulVec_zero_iff.mp (by
    simpa only [star_trivial] using show x₂ ⬝ᵥ (C *ᵥ x₂) = 0 by linarith)
  have hPx : P *ᵥ x = E₂ *ᵥ yd := by
    rw [show x = P⁻¹ *ᵥ (E₂ *ᵥ yd) from rfl, mulVec_mulVec,
      mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP_unit), one_mulVec]
  have hP_val : P *ᵥ x = Sum.elim (B *ᵥ x₂) (0 : p → ℝ) := by
    rw [show x = Sum.elim (0 : n → ℝ) x₂ by rw [hx, hx₁, mulVec_zero, zero_add]]
    ext (i | j) <;> simp [P, fromBlocks_mulVec, hCx₂]
  have hE1Px : E₁ᵀ *ᵥ (P *ᵥ x) = 0 := by rw [hPx, mulVec_mulVec, hE12, zero_mulVec]
  have hBx₂ : B *ᵥ x₂ = 0 := by
    ext i; exact by simpa [E₁, hP_val, transpose_fromRows, fromCols_mulVec] using congrFun hE1Px i
  exact hyd (funext fun j ↦ by simpa [E₂] using congrFun (hPx.symm.trans
    (by ext (i | j) <;> simp [hP_val, hBx₂] : P *ᵥ x = 0)) (Sum.inr j))
private lemma dualization_swap_setup {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C)) (M : Matrix p n ℝ) :
    let P := fromBlocks A B Bᵀ C
    let Q := fromBlocks (-(P⁻¹.toBlocks₂₂)) (-(P⁻¹.toBlocks₂₁)) (-(P⁻¹.toBlocks₂₁))ᵀ
      (-(P⁻¹.toBlocks₁₁))
    let M' : Matrix n p ℝ := -Mᵀ
    (-(P⁻¹.toBlocks₂₂)).IsSymm ∧ (-(P⁻¹.toBlocks₁₁)).IsSymm ∧ IsUnit Q ∧
      (fromRows (1 : Matrix p p ℝ) M')ᵀ * Q * fromRows (1 : Matrix p p ℝ) M' =
        -((fromRows (-Mᵀ) (1 : Matrix p p ℝ))ᵀ * P⁻¹ * fromRows (-Mᵀ) (1 : Matrix p p ℝ)) ∧
      (fromRows (-M'ᵀ) (1 : Matrix n n ℝ))ᵀ * Q⁻¹ * fromRows (-M'ᵀ) (1 : Matrix n n ℝ) =
        -((fromRows (1 : Matrix n n ℝ) M)ᵀ * P * fromRows (1 : Matrix n n ℝ) M) ∧
      -(Q⁻¹.toBlocks₁₁) = C := by
  intro P Q M'
  have hPinvs : P⁻¹.IsSymm :=
    (by ext (i | i) (j | j) <;> simp [P, hA.apply, hC.apply] : P.IsSymm).inv
  have h𝒜s : (-(P⁻¹.toBlocks₂₂)).IsSymm := by
    rw [IsSymm, transpose_neg]; congr 1; ext i j; exact hPinvs.apply (Sum.inr i) (Sum.inr j)
  have h𝒞s : (-(P⁻¹.toBlocks₁₁)).IsSymm := by
    rw [IsSymm, transpose_neg]; congr 1; ext i j; exact hPinvs.apply (Sum.inl i) (Sum.inl j)
  have hQ_eq : Q = -(P⁻¹.submatrix Sum.swap Sum.swap) := by
    ext (i | i) (j | j) <;>
      first | rfl | exact congrArg Neg.neg (hPinvs.apply (Sum.inr j) (Sum.inl i)).symm
  have hre (X : Matrix (n ⊕ p) (n ⊕ p) ℝ) :
      X.submatrix Sum.swap Sum.swap =
        Matrix.reindex (Equiv.sumComm n p) (Equiv.sumComm n p) X := rfl
  have hQ_unit : IsUnit Q := by
    rw [hQ_eq]; have hsub := (isUnit_nonsing_inv_iff.mpr hP_unit).neg
    rw [isUnit_iff_isUnit_det] at hsub ⊢
    rwa [det_neg, hre, det_reindex_self, Fintype.card_sum, add_comm, ← Fintype.card_sum, ← det_neg]
  have hQ_inv : Q⁻¹ = -(P.submatrix Sum.swap Sum.swap) := by
    refine inv_eq_right_inv ?_; rw [hQ_eq, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hre P⁻¹,
      hre P, reindex_apply, reindex_apply, submatrix_mul_equiv,
      nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP_unit)]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hE1' : (fromRows (1 : Matrix p p ℝ) M')ᵀ * Q * fromRows (1 : Matrix p p ℝ) M' =
      -((fromRows (-Mᵀ) (1 : Matrix p p ℝ))ᵀ * P⁻¹ * fromRows (-Mᵀ) (1 : Matrix p p ℝ)) := by
    have hB21 : P⁻¹.toBlocks₂₁ = P⁻¹.toBlocks₁₂ᵀ := by
      ext a b; exact hPinvs.apply (Sum.inl b) (Sum.inr a)
    rw [fromRows_one_transpose_mul_fromBlocks]
    conv_rhs => rw [show P⁻¹ = fromBlocks P⁻¹.toBlocks₁₁ P⁻¹.toBlocks₁₂ P⁻¹.toBlocks₁₂ᵀ
      P⁻¹.toBlocks₂₂ by rw [← hB21, fromBlocks_toBlocks], fromRows_neg_transpose_one_mul_fromBlocks]
    simp only [M', transpose_neg, transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      hB21]; abel
  have hE2' : (fromRows (-M'ᵀ) (1 : Matrix n n ℝ))ᵀ * Q⁻¹ * fromRows (-M'ᵀ) (1 : Matrix n n ℝ) =
      -((fromRows (1 : Matrix n n ℝ) M)ᵀ * P * fromRows (1 : Matrix n n ℝ) M) := by
    rw [hQ_inv, fromBlocks_submatrix_sum_swap_sum_swap, fromBlocks_neg,
      show -B = (-Bᵀ)ᵀ from by rw [transpose_neg, transpose_transpose],
      fromRows_neg_transpose_one_mul_fromBlocks, fromRows_one_transpose_mul_fromBlocks]
    simp [M', Matrix.neg_mul, Matrix.mul_neg]; abel
  exact ⟨h𝒜s, h𝒞s, hQ_unit, hE1', hE2', by
    rw [hQ_inv, fromBlocks_submatrix_sum_swap_sum_swap, fromBlocks_neg, toBlocks_fromBlocks₁₁,
      neg_neg]⟩
/-- Strict Dualization Lemma: primal negativity + `C ⪰ 0` iff dual positivity + `topLeft ⪯ 0`. -/
theorem dualization_strict_iff
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C)) (M : Matrix p n ℝ) :
    ((-((fromRows (1 : Matrix n n ℝ) M)ᵀ * fromBlocks A B Bᵀ C *
        fromRows (1 : Matrix n n ℝ) M)).PosDef ∧ C.PosSemidef) ↔
      (((fromRows (-Mᵀ) (1 : Matrix p p ℝ))ᵀ * (fromBlocks A B Bᵀ C)⁻¹ *
          fromRows (-Mᵀ) (1 : Matrix p p ℝ)).PosDef ∧
        (-(fromBlocks A B Bᵀ C)⁻¹.toBlocks₁₁).PosSemidef) := by
  refine ⟨dualization_strict_fwd hA hC hP_unit M, fun hR ↦ ?_⟩
  obtain ⟨h𝒜s, h𝒞s, hQ_unit, hE1', hE2', htop'⟩ := dualization_swap_setup hA hC hP_unit M
  have hfwd := dualization_strict_fwd h𝒜s h𝒞s hQ_unit (-Mᵀ)
    ⟨by rw [hE1', neg_neg]; exact hR.1, hR.2⟩
  exact ⟨by rw [← hE2']; exact hfwd.1, by rw [← htop']; exact hfwd.2⟩
/-- Non-strict Dualization Lemma for any invertible symmetric `2 × 2` block matrix. -/
theorem dualization_nonstrict_iff
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C)) (M : Matrix p n ℝ) :
    ((-((fromRows (1 : Matrix n n ℝ) M)ᵀ * fromBlocks A B Bᵀ C *
        fromRows (1 : Matrix n n ℝ) M)).PosSemidef ∧ C.PosSemidef) ↔
      (((fromRows (-Mᵀ) (1 : Matrix p p ℝ))ᵀ * (fromBlocks A B Bᵀ C)⁻¹ *
          fromRows (-Mᵀ) (1 : Matrix p p ℝ)).PosSemidef ∧
        (-(fromBlocks A B Bᵀ C)⁻¹.toBlocks₁₁).PosSemidef) := by
  refine ⟨dualization_nonstrict_fwd hA hC hP_unit M, fun hR ↦ ?_⟩
  obtain ⟨h𝒜s, h𝒞s, hQ_unit, hE1', hE2', htop'⟩ := dualization_swap_setup hA hC hP_unit M
  have hfwd := dualization_nonstrict_fwd h𝒜s h𝒞s hQ_unit (-Mᵀ)
    ⟨by rw [hE1', neg_neg]; exact hR.1, hR.2⟩
  exact ⟨by rw [← hE2']; exact hfwd.1, by rw [← htop']; exact hfwd.2⟩
private lemma sigPos_add_card_le_of_nonpos_single {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq γ] (M : Matrix γ γ ℝ) (f : α → γ) (hf : Function.Injective f)
    (hnonpos : ∀ c : α → ℝ,
      (∑ i : α, c i • (Pi.single (f i) (1 : ℝ) : γ → ℝ)) ⬝ᵥ
        (M *ᵥ (∑ i : α, c i • (Pi.single (f i) (1 : ℝ) : γ → ℝ))) ≤ 0) :
    _root_.sigPos M.toQuadraticForm' + Fintype.card α ≤ Fintype.card γ := by
  have hV : ∀ x ∈ Submodule.span ℝ (Set.range fun i : α ↦
      (Pi.single (f i) (1 : ℝ) : γ → ℝ)), M.toQuadraticForm' x ≤ 0 := by
    intro x hx; rw [Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, rfl⟩ := hx
    rw [toQuadraticForm'_apply]; exact hnonpos c
  have hbound := QuadraticForm.sigPos_add_finrank_le_of_nonpos hV
  rwa [finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have := congrFun hg (f i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at this
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [(hf.ne hj).symm]) (by simp)] at this
    simpa using this), Module.finrank_fintype_fun_eq_card] at hbound
/-- Exact inertia `(card n, 0, card p)` under the non-strict primal Dualization hypotheses. -/
theorem matrixInertia_eq_of_dualization_lhs
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {C : Matrix p p ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (hP_unit : IsUnit (fromBlocks A B Bᵀ C)) (M : Matrix p n ℝ)
    (hL : (-((fromRows (1 : Matrix n n ℝ) M)ᵀ * fromBlocks A B Bᵀ C *
        fromRows (1 : Matrix n n ℝ) M)).PosSemidef ∧ C.PosSemidef) :
    matrixInertia (fromBlocks A B Bᵀ C) = (Fintype.card n, 0, Fintype.card p) := by
  let P := fromBlocks A B Bᵀ C
  have hzero : (matrixInertia P).2.1 = 0 := (isUnit_iff_matrixInertia
    (by ext (i | i) (j | j) <;> simp [P, hA.apply, hC.apply] : P.IsSymm)).mp hP_unit
  have hsum := matrixInertia_sum_eq_card P; rw [hzero, add_zero, Fintype.card_sum] at hsum
  let S : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks (1 : Matrix n n ℝ) 0 M (1 : Matrix p p ℝ)
  have hST_unit : IsUnit Sᵀ.det := by rw [det_transpose, det_fromBlocks_zero₁₂, det_one]; simp
  let Q := Sᵀ * P * S
  have hQ_inertia : matrixInertia Q = matrixInertia P := by
    simpa [Q, transpose_transpose] using matrixInertia_congr hST_unit (A := P)
  have hQ_blk : Q = fromBlocks ((fromRows (1 : Matrix n n ℝ) M)ᵀ * P *
      fromRows (1 : Matrix n n ℝ) M) (B + Mᵀ * C) (Bᵀ + C * M) C := by
    rw [show Q = Sᵀ * P * S from rfl, show Sᵀ = fromBlocks (1 : Matrix n n ℝ) Mᵀ 0
        (1 : Matrix p p ℝ) by simp only [S, fromBlocks_transpose, transpose_one, transpose_zero],
      show S = fromBlocks (1 : Matrix n n ℝ) 0 M 1 from rfl, fromBlocks_multiply,
      fromBlocks_multiply, fromRows_one_transpose_mul_fromBlocks]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add]
    congr 1; rw [Matrix.add_mul, Matrix.mul_assoc]; abel
  have hneg_le := sigPos_add_card_le_of_nonpos_single Q Sum.inl Sum.inl_injective fun c ↦ by
    rw [show (∑ i : n, c i • (Pi.single (Sum.inl i) (1 : ℝ) : n ⊕ p → ℝ)) = Sum.elim c 0 by
      ext (i | j) <;> simp [Finset.sum_apply, Pi.single_apply], hQ_blk, fromBlocks_mulVec,
      dotProduct_block]
    simpa [neg_mulVec, dotProduct_neg] using (neg_posSemidef_iff.mp hL.1).2 c
  have hpos_le := sigPos_add_card_le_of_nonpos_single (-Q) Sum.inr Sum.inr_injective fun d ↦ by
    rw [show (∑ j : p, d j • (Pi.single (Sum.inr j) (1 : ℝ) : n ⊕ p → ℝ)) =
        Sum.elim (0 : n → ℝ) d by ext (i | j) <;> simp [Finset.sum_apply, Pi.single_apply],
      neg_mulVec, dotProduct_neg, hQ_blk, fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add, zero_dotProduct]
    exact neg_nonpos.mpr (by simpa only [star_trivial] using hL.2.dotProduct_mulVec_nonneg d)
  rw [Fintype.card_sum] at hneg_le; rw [Fintype.card_sum, Matrix.toQuadraticForm'_neg, sigPos_neg]
    at hpos_le
  change (matrixInertia Q).2.2 + Fintype.card n ≤ _ at hneg_le
  change (matrixInertia Q).1 + Fintype.card p ≤ _ at hpos_le
  rw [hQ_inertia] at hneg_le hpos_le; dsimp only [P] at hsum hzero hneg_le hpos_le
  refine Prod.ext (by dsimp only; omega) (Prod.ext hzero (by dsimp only; omega))
end DualizationLemma

/-! ### 3. Undirected Weighted Graphs, Laplacians, Flows, Pseudoinverse, and Bounds -/

section GraphTheory
variable {V m : Type*}

/-- Weighted adjacency matrix of a simple graph `G` with edge weights `w`. -/
@[expose, nolint defsWithUnderscore]
def weightedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    Matrix V V ℝ := Matrix.of fun i j ↦ if G.Adj i j then w i j else 0
theorem weightedAdjMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    weightedAdjMatrix G w = Matrix.of fun i j ↦ if G.Adj i j then w i j else 0 := rfl
@[simp, grind =] theorem weightedAdjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (i j : V) : weightedAdjMatrix G w i j = if G.Adj i j then w i j else 0 := rfl
theorem weightedAdjMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (i : V) :
    weightedAdjMatrix G w i i = 0 := by simp
theorem isSymm_weightedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw : ∀ i j, G.Adj i j → w i j = w j i) : (weightedAdjMatrix G w).IsSymm := by
  ext i j; simp only [transpose_apply, weightedAdjMatrix_apply, G.adj_comm i j]
  split_ifs with h <;> [exact hw j i h; rfl]
theorem isNonnegWeightMatrix_weightedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    (weightedAdjMatrix G w).IsNonnegWeightMatrix := fun i j ↦ by
  simp only [weightedAdjMatrix_apply]; split_ifs with h <;> [exact hw i j h; exact le_rfl]
theorem isStronglyConnected_weightedAdjMatrix_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ i j, G.Adj i j → 0 < w i j) :
    (weightedAdjMatrix G w).IsStronglyConnected ↔ G.Connected := by
  have hadj : ∀ i j, (weightedAdjMatrix G w).supportDigraph.Adj i j ↔ G.Adj i j := fun i j ↦ by
    simp only [supportDigraph_adj, weightedAdjMatrix_apply]; constructor
    · intro hp; split_ifs at hp with h <;> [exact h; exact absurd hp (lt_irrefl 0)]
    · intro h; rw [ite_eq_left_iff.mpr fun hna ↦ absurd h hna]; exact hw i j h
  constructor
  · refine fun hc ↦ ⟨fun i j ↦ ?_⟩; induction hc i j with
    | refl => exact .refl i
    | tail _ hs ih => exact ih.trans ((hadj _ _).mp hs).reachable
  · rintro ⟨hr⟩ i j; obtain ⟨wk⟩ := hr i j; induction wk with
    | nil => exact .refl
    | cons hs _ ih => exact .head ((hadj _ _).mpr hs) ih
/-- Diagonal degree matrix `D = diag(A.outWeight)`. -/
@[expose, nolint defsWithUnderscore]
def degreeMatrix [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal A.outWeight
theorem degreeMatrix_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    degreeMatrix A = Matrix.diagonal A.outWeight := rfl
@[simp, grind =] theorem degreeMatrix_apply [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (i j : V) : degreeMatrix A i j = if i = j then A.outWeight i else 0 := rfl
/-- Minimum weighted out-degree across vertices (`0` if `V` is empty). -/
@[expose, nolint defsWithUnderscore]
noncomputable def minDegree [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  let _ := Classical.propDecidable (Nonempty V)
  if h : Nonempty V then Finset.univ.inf' (@Finset.univ_nonempty V _ h) A.outWeight else 0
theorem minDegree_def [Fintype V] (A : Matrix V V ℝ) : minDegree A =
    let _ := Classical.propDecidable (Nonempty V)
    if h : Nonempty V then Finset.univ.inf' (@Finset.univ_nonempty V _ h) A.outWeight else 0 := rfl
theorem minDegree_le_outWeight [Fintype V] (A : Matrix V V ℝ) (i : V) :
    minDegree A ≤ A.outWeight i := by
  classical
  rw [minDegree_def]; dsimp only; split_ifs with hne
  · exact Finset.inf'_le A.outWeight (Finset.mem_univ i)
  · exact absurd ⟨i⟩ hne
/-- All-ones matrix `1_{V × V}` over `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def allOnesMatrix (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
theorem allOnesMatrix_def (V : Type*) : allOnesMatrix V = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
@[simp, grind =] theorem allOnesMatrix_apply (V : Type*) (i j : V) : allOnesMatrix V i j = 1 := rfl
theorem isSymm_allOnesMatrix (V : Type*) : (allOnesMatrix V).IsSymm := by ext i j; rfl
theorem posSemidef_allOnesMatrix [Finite V] : (allOnesMatrix V).PosSemidef := by
  have := Fintype.ofFinite V
  refine posSemidef_iff_isSymm_real.mpr ⟨isSymm_allOnesMatrix V, fun x ↦ ?_⟩
  rw [show x ⬝ᵥ (allOnesMatrix V *ᵥ x) = (∑ i : V, x i) ^ 2 by
    simp only [dotProduct, mulVec, allOnesMatrix_apply, one_mul, Finset.sum_mul, sq]]
  exact sq_nonneg _
theorem allOnesMatrix_mul_self [Fintype V] :
    allOnesMatrix V * allOnesMatrix V = (Fintype.card V : ℝ) • allOnesMatrix V := by
  ext i j; simp [Matrix.mul_apply, allOnesMatrix_apply]
/-- Orthogonal projector `I - (1/|V|) 1 1ᵀ` onto vectors orthogonal to the all-ones vector. -/
@[expose, nolint defsWithUnderscore]
noncomputable def centeringProj (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V
theorem centeringProj_def [Fintype V] [DecidableEq V] :
    centeringProj V = 1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := rfl
theorem isSymm_centeringProj [Fintype V] [DecidableEq V] : (centeringProj V).IsSymm := by
  rw [centeringProj_def, IsSymm, transpose_sub, transpose_one, transpose_smul,
    (isSymm_allOnesMatrix V).eq]

section UndirectedLaplacian
variable [Fintype V]
theorem outWeight_pos_of_isStronglyConnected [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (i : V) :
    0 < A.outWeight i := by
  obtain ⟨j, hij⟩ := exists_ne i
  rcases Relation.ReflTransGen.cases_head
    ((isStronglyConnected_iff_forall_ne_reflTransGen A).mp hconn i j) with rfl | ⟨k, hik, _⟩
  · exact absurd rfl hij
  · rw [outWeight_def]; exact Finset.sum_pos' (fun l _ ↦ hnn i l) ⟨k, Finset.mem_univ k, hik.2⟩
theorem minDegree_pos_of_isStronglyConnected [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) : 0 < minDegree A := by
  classical
  rw [minDegree_def]; dsimp only; split_ifs with hne
  · exact (Finset.lt_inf'_iff (@Finset.univ_nonempty V _ hne)).mpr fun i _ ↦
      outWeight_pos_of_isStronglyConnected hnn hconn i
  · exact absurd (inferInstance : Nonempty V) hne

variable [DecidableEq V]
theorem laplacian_isSymm {A : Matrix V V ℝ} (hsym : A.IsSymm) : A.outLaplacian.IsSymm :=
  (isSymm_outLaplacian_iff A).mpr hsym
theorem laplacian_posSemidef {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) : A.outLaplacian.PosSemidef := by
  rw [← symOutLaplacian_eq_of_isSymm hsym]
  exact posSemidef_symOutLaplacian_of_isWeightBalanced hnn hsym.isWeightBalanced
theorem laplacian_mulVec_ones (A : Matrix V V ℝ) : A.outLaplacian *ᵥ (fun _ ↦ 1) = 0 :=
  outLaplacian_mulVec_const A 1
theorem laplacian_mul_allOnesMatrix {A : Matrix V V ℝ} (hsym : A.IsSymm) :
    A.outLaplacian * allOnesMatrix V = 0 ∧ allOnesMatrix V * A.outLaplacian = 0 := by
  have hR : A.outLaplacian * allOnesMatrix V = 0 := by
    ext i j; simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (laplacian_mulVec_ones A) i
  refine ⟨hR, by have ht := congrArg Matrix.transpose hR; rwa [transpose_mul, transpose_zero,
    (isSymm_allOnesMatrix V).eq, (laplacian_isSymm hsym).eq] at ht⟩
theorem posDef_degreeMatrix [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) : (degreeMatrix A).PosDef :=
  PosDef.diagonal fun i ↦ outWeight_pos_of_isStronglyConnected hnn hconn i
theorem degreeMatrix_inv [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    (degreeMatrix A)⁻¹ = Matrix.diagonal (fun i ↦ (A.outWeight i)⁻¹) := by
  refine inv_eq_right_inv ?_; rw [degreeMatrix_def, diagonal_mul_diagonal]
  convert diagonal_one with i
  exact mul_inv_cancel₀ (outWeight_pos_of_isStronglyConnected hnn hconn i).ne'
/-- Smallest eigenvalue of an undirected nonnegative-weight graph Laplacian is `0`. -/
theorem laplacian_ascEigenvalues_zero [Nonempty V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm) :
    ascEigenvalues (laplacian_posSemidef hnn hsym).isHermitian ⟨0, Fintype.card_pos⟩ = 0 := by
  let hL := (laplacian_posSemidef hnn hsym).isHermitian
  have hrank_lt : A.outLaplacian.rank < Fintype.card V := by
    let _ : Nontrivial (LinearMap.ker A.outLaplacian.mulVecLin) :=
      ⟨⟨⟨fun _ ↦ 1, laplacian_mulVec_ones A⟩, 0,
        fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) (Classical.arbitrary V))⟩⟩
    have hker_pos := Module.finrank_pos (R := ℝ) (M := LinearMap.ker A.outLaplacian.mulVecLin)
    have hsum := LinearMap.finrank_range_add_finrank_ker A.outLaplacian.mulVecLin
    change A.outLaplacian.rank + Module.finrank ℝ (LinearMap.ker A.outLaplacian.mulVecLin) =
      Module.finrank ℝ (V → ℝ) at hsum
    rw [Module.finrank_fintype_fun_eq_card] at hsum; omega
  rw [hL.rank_eq_card_non_zero_eigs] at hrank_lt
  obtain ⟨i₀, hi₀⟩ : ∃ i : V, hL.eigenvalues i = 0 := by
    by_contra hne; push Not at hne
    have hcard : Fintype.card {i // hL.eigenvalues i ≠ 0} = Fintype.card V := by
      rw [Fintype.card_subtype, Finset.filter_eq_self.mpr fun i _ ↦ hne i, Finset.card_univ]
    omega
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hk₀ : hL.eigenvalues₀ (e.symm i₀) = 0 := by simpa [IsHermitian.eigenvalues, e] using hi₀
  rw [ascEigenvalues_def, show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev =
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ by ext; simp [Fin.val_rev]]
  refine le_antisymm (hk₀ ▸ hL.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i₀).isLt)) ?_
  simpa [IsHermitian.eigenvalues, e] using (laplacian_posSemidef hnn hsym).eigenvalues_nonneg
    (e ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩)
private lemma finrank_ker_outLaplacian_eq_one_iff [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm) :
    Module.finrank ℝ (LinearMap.ker A.outLaplacian.mulVecLin) = 1 ↔ A.IsStronglyConnected := by
  classical
  constructor
  · intro hfin; rw [isStronglyConnected_iff_no_cut (fun i j _ ↦ hnn i j)]; intro s hs hne hcut
    let x₁ : V → ℝ := fun _ ↦ 1; let x₂ : V → ℝ := fun i ↦ if i ∈ s then 1 else 0
    have hx₁ : x₁ ∈ LinearMap.ker A.outLaplacian.mulVecLin := laplacian_mulVec_ones A
    have hx₂ : x₂ ∈ LinearMap.ker A.outLaplacian.mulVecLin := by
      rw [LinearMap.mem_ker]; ext i
      simp only [mulVecLin_apply, outLaplacian_mulVec_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · simp [x₂, hi, hj]
      · simp [x₂, hi, hj, hcut i hi j hj]
      · have hji : A i j = 0 := by rw [← hsym.apply i j]; exact hcut j hj i hi
        simp [x₂, hi, hj, hji]
      · simp [x₂, hi, hj]
    have hli : LinearIndependent ℝ ![x₁, x₂] := by
      obtain ⟨i₀, hi₀⟩ := hs
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : V, j₀ ∉ s := by
        by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      have hi' : g 0 + g 1 = 0 := by simpa [x₁, x₂, hi₀] using congrFun hg i₀
      have hj' : g 0 = 0 := by simpa [x₁, x₂, hj₀] using congrFun hg j₀
      have hg1 : g 1 = 0 := by linarith
      intro k; fin_cases k <;> [exact hj'; exact hg1]
    have hle2 := Submodule.finrank_mono (Submodule.span_le.mpr <| by
      rintro _ ⟨k, rfl⟩; fin_cases k <;> [exact hx₁; exact hx₂] :
      Submodule.span ℝ (Set.range ![x₁, x₂]) ≤ LinearMap.ker A.outLaplacian.mulVecLin)
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hle2; omega
  · intro hconn
    rw [show LinearMap.ker A.outLaplacian.mulVecLin = Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} from
      le_antisymm (fun x hx ↦ by
        have hconst := (outLaplacian_mulVec_eq_zero_iff_forall_eq hnn hconn).mp hx
        obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
        exact Submodule.mem_span_singleton.mpr ⟨x i₀, funext fun i ↦ by simp [hconst i i₀]⟩)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (laplacian_mulVec_ones A))]
    exact finrank_span_singleton (fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V)))
/-- Algebraic connectivity (`ascEigenvalues 1 > 0`) characterizes strong connectivity. -/
theorem laplacian_ascEigenvalues_one_pos_iff [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm) :
    0 < ascEigenvalues (laplacian_posSemidef hnn hsym).isHermitian
        ⟨1, Fintype.one_lt_card⟩ ↔ A.IsStronglyConnected := by
  classical
  let hL := (laplacian_posSemidef hnn hsym).isHermitian
  have hsum := LinearMap.finrank_range_add_finrank_ker A.outLaplacian.mulVecLin
  change A.outLaplacian.rank + Module.finrank ℝ (LinearMap.ker A.outLaplacian.mulVecLin) =
    Module.finrank ℝ (V → ℝ) at hsum
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hzero_count : (Finset.univ.filter fun k ↦ hL.eigenvalues₀ k = 0).card =
      Module.finrank ℝ (LinearMap.ker A.outLaplacian.mulVecLin) := by
    rw [hL.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hsum
    have hpart := Finset.card_filter_add_card_filter_not (fun i : V ↦ hL.eigenvalues i = 0)
      (s := Finset.univ)
    simp only [Finset.card_univ, ← ne_eq] at hpart
    rw [show (Finset.univ.filter fun k ↦ hL.eigenvalues₀ k = 0).card =
        (Finset.univ.filter fun i : V ↦ hL.eigenvalues i = 0).card from
      Finset.card_bij (fun k _ ↦ e k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [IsHermitian.eigenvalues, e] using (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [IsHermitian.eigenvalues] using (Finset.mem_filter.mp hi).2⟩,
          e.apply_symm_apply i⟩)]; omega
  let klast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  let k2 : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩
  have hlast_zero : hL.eigenvalues₀ klast = 0 := by
    simpa only [ascEigenvalues_def, show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev =
      klast by ext; simp [Fin.val_rev, klast]] using laplacian_ascEigenvalues_zero hnn hsym
  rw [← finrank_ker_outLaplacian_eq_one_iff hnn hsym, ascEigenvalues_def,
    show (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev = k2 by ext; simp [Fin.val_rev, k2]]
  constructor
  · intro hpos
    have hge1 : 1 ≤ (Finset.univ.filter fun k ↦ hL.eigenvalues₀ k = 0).card :=
      Finset.card_pos.mpr ⟨klast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_zero⟩⟩
    have hle1 : (Finset.univ.filter fun k ↦ hL.eigenvalues₀ k = 0).card ≤ 1 := by
      simpa using Finset.card_le_card (show (Finset.univ.filter fun k ↦ hL.eigenvalues₀ k = 0) ⊆
        {klast} from fun k hk ↦ by
        rw [Finset.mem_singleton]; by_contra hne
        have hk_le : k ≤ k2 := Fin.le_def.mpr (by
          have := k.isLt; simp [klast, k2, Fin.ext_iff] at hne ⊢; omega)
        exact (hpos.trans_le (hL.eigenvalues₀_antitone hk_le)).ne' (Finset.mem_filter.mp hk).2)
    rw [← hzero_count]; omega
  · intro hfin1; rw [← hzero_count] at hfin1; by_contra hle; push Not at hle
    have hge2 := Finset.card_le_card (show {k2, klast} ⊆
        Finset.univ.filter (fun k ↦ hL.eigenvalues₀ k = 0) from fun k hk ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle (by
          simpa [IsHermitian.eigenvalues, e] using
            (laplacian_posSemidef hnn hsym).eigenvalues_nonneg (e k2))⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_zero⟩)
    rw [Finset.card_pair (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by
      have := Fintype.one_lt_card (α := V); omega)))] at hge2; omega
theorem laplacian_lyapunov_one {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) :
    ((1 : Matrix V V ℝ) * A.outLaplacian + A.outLaplacian * (1 : Matrix V V ℝ)ᵀ).PosSemidef := by
  rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
  exact (laplacian_posSemidef hnn hsym).add (laplacian_posSemidef hnn hsym)
/-- Lyapunov inequality `(I ⊗ 𝒱) (L ⊗ I) + (L ⊗ I) (I ⊗ 𝒱)ᵀ ⪰ 0` for Kronecker Laplacians. -/
theorem extendedLaplacian_lyapunov [Fintype m] [DecidableEq m]
    {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    {𝒱 : Matrix m m ℝ} (h𝒱 : 𝒱.PosSemidef) :
    let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ); let Vmat := (1 : Matrix V V ℝ) ⊗ₖ 𝒱
    (Vmat * L + L * Vmatᵀ).PosSemidef := by
  intro L Vmat
  rw [show Vmat * L = A.outLaplacian ⊗ₖ 𝒱 by
      simp only [Vmat, L, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    show L * Vmatᵀ = A.outLaplacian ⊗ₖ 𝒱ᵀ by
      simp only [Vmat, L, transpose_kronecker, transpose_one, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul],
    ← kronecker_add, (Matrix.isHermitian_iff_isSymm.mp h𝒱.isHermitian).eq]
  exact (laplacian_posSemidef hnn hsym).kronecker (h𝒱.add h𝒱)
theorem laplacian_pinv_isSymm {A : Matrix V V ℝ} (hsym : A.IsSymm) :
    A.outLaplacian.pinv.IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, IsHermitian, ← pinv_conjTranspose,
    (Matrix.isHermitian_iff_isSymm.mpr (laplacian_isSymm hsym)).eq]
theorem laplacian_pinv_posSemidef {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) : A.outLaplacian.pinv.PosSemidef := by
  rw [show A.outLaplacian.pinv = A.outLaplacian.pinvᵀ * A.outLaplacian * A.outLaplacian.pinv by
    rw [(laplacian_pinv_isSymm hsym).eq, pinv_mul_self_mul_pinv]]
  exact posSemidef_transpose_mul_mul (laplacian_posSemidef hnn hsym) A.outLaplacian.pinv
theorem laplacian_pinv_mulVec_ones {A : Matrix V V ℝ} (hsym : A.IsSymm) :
    A.outLaplacian.pinv *ᵥ (fun _ ↦ 1) = 0 := by
  rw [show A.outLaplacian.pinv = A.outLaplacian.pinv * A.outLaplacian.pinv * A.outLaplacian by
    calc A.outLaplacian.pinv = A.outLaplacian.pinv * A.outLaplacian * A.outLaplacian.pinv :=
          (pinv_mul_self_mul_pinv _).symm
      _ = A.outLaplacian.pinv * (A.outLaplacian * A.outLaplacian.pinv)ᵀ := by
          rw [Matrix.mul_assoc, (Matrix.isHermitian_iff_isSymm.mp
            (isHermitian_mul_pinv A.outLaplacian)).eq]
      _ = A.outLaplacian.pinv * A.outLaplacian.pinv * A.outLaplacian := by
          rw [transpose_mul, (laplacian_pinv_isSymm hsym).eq, (laplacian_isSymm hsym).eq,
            ← Matrix.mul_assoc],
    ← mulVec_mulVec, ← mulVec_mulVec, laplacian_mulVec_ones, mulVec_zero, mulVec_zero]
theorem laplacian_pinv_mul_allOnesMatrix {A : Matrix V V ℝ} (hsym : A.IsSymm) :
    A.outLaplacian.pinv * allOnesMatrix V = 0 ∧ allOnesMatrix V * A.outLaplacian.pinv = 0 := by
  have hR : A.outLaplacian.pinv * allOnesMatrix V = 0 := by
    ext i j; simpa [Matrix.mul_apply, mulVec, dotProduct] using
      congrFun (laplacian_pinv_mulVec_ones hsym) i
  refine ⟨hR, by have ht := congrArg Matrix.transpose hR; rwa [transpose_mul, transpose_zero,
    (isSymm_allOnesMatrix V).eq, (laplacian_pinv_isSymm hsym).eq] at ht⟩
/-- Left-product identity `L⁺ L = I - (1/|V|) 1 1ᵀ` for connected weighted graphs. -/
theorem laplacian_pinv_mul_self [Nonempty V] {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hconn : A.IsStronglyConnected) : A.outLaplacian.pinv * A.outLaplacian = centeringProj V := by
  let L := A.outLaplacian; let P := L.pinv * L
  ext i j; have hx : ∀ x : V → ℝ, P *ᵥ x = centeringProj V *ᵥ x := fun x ↦ by
    have hconst := (outLaplacian_mulVec_eq_zero_iff_forall_eq hnn hconn).mp (by
      rw [mulVec_sub, mulVec_mulVec, show L * P = L * L.pinv * L by simp [P, Matrix.mul_assoc],
        mul_pinv_mul_self, sub_self] : L *ᵥ (x - P *ᵥ x) = 0)
    obtain ⟨i₀⟩ := (inferInstance : Nonempty V); let c := (x - P *ᵥ x) i₀
    have hdiff : x - P *ᵥ x = fun _ ↦ c := funext fun k ↦ hconst k i₀
    have hsum_P : ∑ k : V, (P *ᵥ x) k = 0 := by
      rw [show ∑ k : V, (P *ᵥ x) k = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (P *ᵥ x) by simp [dotProduct],
        dotProduct_mulVec, ← mulVec_transpose,
        (Matrix.isHermitian_iff_isSymm.mp (isHermitian_pinv_mul L)).eq,
        ← mulVec_mulVec, laplacian_mulVec_ones, mulVec_zero, zero_dotProduct]
    have hsum_x : ∑ k : V, x k = (Fintype.card V : ℝ) * c := by
      rw [show ∑ k : V, x k = ∑ k : V, ((x - P *ᵥ x) k + (P *ᵥ x) k) from
        Finset.sum_congr rfl fun _ _ ↦ by simp, Finset.sum_add_distrib, hsum_P]
      simp_rw [hdiff]; simp
    have hc : c = (Fintype.card V : ℝ)⁻¹ * ∑ k : V, x k := by
      have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard] at hsum_x ⊢; linarith
    ext k; have hPk : (P *ᵥ x) k = x k - c := by
      have := congrFun hdiff k; simp only [Pi.sub_apply] at this; linarith
    rw [hPk, hc, centeringProj_def, sub_mulVec, one_mulVec, smul_mulVec]
    simp [mulVec, dotProduct, allOnesMatrix_apply]
  simpa [mulVec_single_one] using congrFun (hx (Pi.single j 1)) i
/-- Right-product identity `L L⁺ = I - (1/|V|) 1 1ᵀ` for connected weighted graphs. -/
theorem laplacian_mul_pinv [Nonempty V] {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) (hconn : A.IsStronglyConnected) :
    A.outLaplacian * A.outLaplacian.pinv = centeringProj V := by
  have ht := congrArg Matrix.transpose (laplacian_pinv_mul_self hnn hconn)
  rwa [transpose_mul, (laplacian_isSymm hsym).eq, (laplacian_pinv_isSymm hsym).eq,
    isSymm_centeringProj.eq] at ht
/-- Regularized Laplacian inverse formula `(L + (β/|V|) 1 1ᵀ)⁻¹ = L⁺ + (1/(β|V|)) 1 1ᵀ`. -/
theorem inv_laplacian_add_allOnes [Nonempty V] {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) (hconn : A.IsStronglyConnected) {β : ℝ} (hβ : 0 < β) :
    (A.outLaplacian + (β / Fintype.card V) • allOnesMatrix V).PosDef ∧
      (A.outLaplacian + (β / Fintype.card V) • allOnesMatrix V)⁻¹ =
        A.outLaplacian.pinv + (1 / (β * Fintype.card V)) • allOnesMatrix V := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (A.outLaplacian + (β / Fintype.card V) • allOnesMatrix V) *
      (A.outLaplacian.pinv + (1 / (β * Fintype.card V)) • allOnesMatrix V) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, _root_.smul_smul, allOnesMatrix_mul_self,
      (laplacian_mul_allOnesMatrix hsym).1, (laplacian_pinv_mul_allOnesMatrix hsym).2,
      laplacian_mul_pinv hnn hsym hconn, smul_zero, smul_zero, add_zero, zero_add,
      _root_.smul_smul, centeringProj_def,
      show (1 / (β * Fintype.card V)) * (β / Fintype.card V) * Fintype.card V =
        (Fintype.card V : ℝ)⁻¹ by field_simp [hβ.ne', hN], sub_add_cancel]
  exact ⟨((laplacian_posSemidef hnn hsym).add (posSemidef_allOnesMatrix.smul
    (div_nonneg hβ.le hNpos.le))).posDef_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨_, hmul⟩),
    inv_eq_right_inv hmul⟩
/-- Upper Loewner bound `L ⪯ 2 D` for undirected nonnegative-weight graph Laplacians. -/
theorem laplacian_le_two_mul_degreeMatrix {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) : ((2 : ℝ) • degreeMatrix A - A.outLaplacian).PosSemidef := by
  refine posSemidef_iff_isSymm_real.mpr ⟨((isSymm_diagonal A.outWeight).smul 2).sub
    (laplacian_isSymm hsym), fun x ↦ ?_⟩
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg,
    degreeMatrix_def, show x ⬝ᵥ (diagonal A.outWeight *ᵥ x) = ∑ i : V, A.outWeight i * (x i) ^ 2 by
      simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  linarith [dotProduct_outLaplacian_mulVec_le_two_mul_outWeight hnn hsym.isWeightBalanced x]
/-- Lower Loewner bound `(1/3) D⁻¹ ⪯ L⁺ + (d_min |V|)⁻¹ 1 1ᵀ` for connected weighted graphs. -/
theorem laplacian_pinv_add_allOnes_ge_inv_three_degreeMatrix [Nontrivial V]
    {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) :
    (A.outLaplacian.pinv + (minDegree A * Fintype.card V)⁻¹ • allOnesMatrix V -
      (3 : ℝ)⁻¹ • (degreeMatrix A)⁻¹).PosSemidef := by
  have hd_pos := minDegree_pos_of_isStronglyConnected hnn hconn
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hJ_le_D :
      (degreeMatrix A - (minDegree A / Fintype.card V) • allOnesMatrix V).PosSemidef := by
    refine posSemidef_iff_isSymm_real.mpr
      ⟨(isSymm_diagonal _).sub ((isSymm_allOnesMatrix V).smul _), fun x ↦ ?_⟩
    have hcs : (∑ i : V, x i) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i : V, (x i) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg,
      degreeMatrix_def, show x ⬝ᵥ (allOnesMatrix V *ᵥ x) = (∑ i : V, x i) ^ 2 by
        simp only [dotProduct, mulVec, allOnesMatrix_apply, one_mul, Finset.sum_mul, sq]]
    calc (minDegree A / Fintype.card V) * (∑ i : V, x i) ^ 2
        ≤ (minDegree A / Fintype.card V) * ((Fintype.card V : ℝ) * ∑ i : V, (x i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (div_nonneg hd_pos.le hN_pos.le)
      _ = ∑ i : V, minDegree A * (x i) ^ 2 := by field_simp [hN_pos.ne']; rw [Finset.mul_sum]
      _ ≤ x ⬝ᵥ (diagonal A.outWeight *ᵥ x) := by
          simp only [dotProduct, mulVec_diagonal]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [show x i * (A.outWeight i * x i) = A.outWeight i * (x i) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (minDegree_le_outWeight A i) (sq_nonneg _)
  obtain ⟨hreg_pd, hreg_inv⟩ := inv_laplacian_add_allOnes hnn hsym hconn hd_pos
  have hinv := (posSemidef_inv_sub_inv_iff hreg_pd
    ((posDef_degreeMatrix hnn hconn).smul (by norm_num : (0 : ℝ) < 3))).mp (by
      rw [show (3 : ℝ) • degreeMatrix A -
          (A.outLaplacian + (minDegree A / Fintype.card V) • allOnesMatrix V) =
          ((2 : ℝ) • degreeMatrix A - A.outLaplacian) +
            (degreeMatrix A - (minDegree A / Fintype.card V) • allOnesMatrix V) by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring]
      exact (laplacian_le_two_mul_degreeMatrix hnn hsym).add hJ_le_D)
  rw [hreg_inv, show ((3 : ℝ) • degreeMatrix A)⁻¹ = (3 : ℝ)⁻¹ • (degreeMatrix A)⁻¹ from
    inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, _root_.smul_smul,
      mul_inv_cancel₀ (by norm_num), one_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (posDef_degreeMatrix hnn hconn).isUnit)]),
    one_div] at hinv; exact hinv
/-- Kronecker-lifted upper bound `L ⊗ I ⪯ 2 (D ⊗ I)`. -/
theorem kronLap_le_two_mul_kronDeg [DecidableEq m]
    {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm) :
    ((2 : ℝ) • (degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ)) -
      (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ))).PosSemidef := by
  rw [← smul_kronecker, ← sub_kronecker]
  exact posSemidef_kronecker_one (laplacian_le_two_mul_degreeMatrix hnn hsym)
/-- Kronecker-lifted lower bound `(1/3)(D ⊗ I)⁻¹ ⪯ (L ⊗ I)⁺ + (d_min |V|)⁻¹ (1 1ᵀ ⊗ I)`. -/
theorem kronLap_pinv_add_ge_inv_three_kronDeg [Nontrivial V] [Fintype m] [DecidableEq m]
    {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) :
    ((A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)).pinv +
      (minDegree A * Fintype.card V)⁻¹ • (allOnesMatrix V ⊗ₖ (1 : Matrix m m ℝ)) -
      (3 : ℝ)⁻¹ • (degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ))⁻¹).PosSemidef := by
  rw [pinv_kronecker_one, (inv_kronecker_one (m := m) (posDef_degreeMatrix hnn hconn).isUnit).2,
    ← smul_kronecker, ← smul_kronecker, ← add_kronecker, ← sub_kronecker]
  exact posSemidef_kronecker_one
    (laplacian_pinv_add_allOnes_ge_inv_three_degreeMatrix hnn hsym hconn)
end UndirectedLaplacian
end GraphTheory

/-! ### 4. Active Non-Degenerate Witnesses -/

section Witnesses
/-- Explicit `1 × 1` / `2 × 2` block witness for Haynsworth inertia and strict dualization. -/
theorem dualization_fin_one_fin_two_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    let B : Matrix (Fin 1) (Fin 2) ℝ := 0; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 1) ℝ := 0; let P := fromBlocks A B Bᵀ C
    IsUnit P ∧ matrixInertia P = (1, 0, 2) ∧
      (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) M)ᵀ * P *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) M)).PosDef ∧
      ((fromRows (-Mᵀ) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * P⁻¹ *
        fromRows (-Mᵀ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      (-(P⁻¹.toBlocks₁₁)).PosSemidef := by
  intro A B C M P
  have hA_sym : A.IsSymm := by ext i j; rfl
  have hA_neg : (-A).PosDef := posDef_iff_isSymm_real.mpr ⟨hA_sym.neg, fun x hx ↦ by
    simpa [A, dotProduct, mulVec] using mul_self_pos.mpr
      (fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h) : x 0 ≠ 0)⟩
  have hP_unit : IsUnit P := isUnit_fromBlocks_of_neg_posDef_of_posDef hA_neg PosDef.one
  have hIn : matrixInertia P = (1, 0, 2) := by
    rw [haynsworth_inertia₁₁ B C hA_sym (isUnit_of_neg_posDef hA_neg),
      (neg_posDef_iff_matrixInertia.mp hA_neg).2, show C - Bᵀ * A⁻¹ * B = C from by simp [B],
      (posDef_iff_matrixInertia.mp (PosDef.one : C.PosDef)).2]; simp
  have hE1 : (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) M)ᵀ * P *
      fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) M)).PosDef := by
    rw [fromRows_one_transpose_mul_fromBlocks, show A + B * M + Mᵀ * Bᵀ + Mᵀ * C * M = A from by
      ext i j; simp [B, M]]; exact hA_neg
  have hD := (dualization_strict_iff hA_sym isSymm_one hP_unit M).mp
    ⟨hE1, (PosDef.one : C.PosDef).posSemidef⟩
  exact ⟨hP_unit, hIn, hE1, hD.1, hD.2⟩
/-- Weighted 3-vertex path witness verifying connectivity and both spectral Laplacian bounds. -/
theorem weighted_path3_laplacian_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3 else 0
    A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ A.IsStronglyConnected ∧
      0 < ascEigenvalues (laplacian_posSemidef (A := A) (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])).isHermitian ⟨1, by decide⟩ ∧
      ((2 : ℝ) • degreeMatrix A - A.outLaplacian).PosSemidef ∧
      (A.outLaplacian.pinv + (minDegree A * 3)⁻¹ • allOnesMatrix (Fin 3) -
        (3 : ℝ)⁻¹ • (degreeMatrix A)⁻¹).PosSemidef := by
  intro A
  have hnn : A.IsNonnegWeightMatrix := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hsym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hconn : A.IsStronglyConnected := fun i j ↦ by
    have ⟨h01, h12, h10, h21⟩ : A.supportDigraph.Adj 0 1 ∧ A.supportDigraph.Adj 1 2 ∧
        A.supportDigraph.Adj 1 0 ∧ A.supportDigraph.Adj 2 1 := by simp [A]
    fin_cases i <;> fin_cases j <;> [exact .refl; exact .single h01; exact .head h01 (.single h12);
      exact .single h10; exact .refl; exact .single h12; exact .head h21 (.single h10);
      exact .single h21; exact .refl]
  refine ⟨hnn, hsym, hconn, (laplacian_ascEigenvalues_one_pos_iff hnn hsym).mpr hconn,
    laplacian_le_two_mul_degreeMatrix hnn hsym,
    by simpa using laplacian_pinv_add_allOnes_ge_inv_three_degreeMatrix hnn hsym hconn⟩
end Witnesses
end Papers.arxiv_2311_08088
