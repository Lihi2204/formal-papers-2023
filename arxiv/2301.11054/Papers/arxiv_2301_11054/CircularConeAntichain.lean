module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2301_11054.CircularConeGeometry

import PaperLib.Analysis.OperatorSystem.Basic
import PaperLib.Analysis.OperatorSystem.FreeDuality
import PaperLib.Analysis.OperatorSystem.PolyhedralSystem
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2301_11054.CircularConeDeriv
import Papers.arxiv_2301_11054.CircularConeHierarchy

/-!
# Explicit Pairwise-Incomparable LMI Antichain for the Circular Cone

This module constructs an explicit infinite pairwise-incomparable sequence of Hermitian matrix
tuples `(M k)` all defining the three-dimensional standard circular cone $D \subseteq \mathbb{R}^3$
such that for all `j ≠ k`, neither `M k` arises from `M j` nor `M j` arises from `M k` by sums of
matrix compressions (`arXiv:2301.11054v1`).

Each `M k` is the block-diagonal direct sum of Sanyal's odd-polygon LMI `sanyalLmi (r k)` and a
2-by-2 Hermitian block `antichainBlock (u k)` parametrized by `u k = k / (4 (k + 1)) ∈ [0, 1/4)`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».exists_antichain_lmi_sequence_circularCone`

## Source correspondence

- `OSaNRfinal.tex:301-302` (Corollary 3.9, Section 3.1 `OSaNRfinal.tex:166`): infinite
  pairwise-incomparable sequence of LMI definitions of $D$.

## Formalization notes

- Simultaneous strengthening: `exists_antichain_lmi_sequence_circularCone` establishes full
  pairwise incomparability (`∀ j ≠ k`), implying both the literal Corollary 3.9 statement and the
  weaker-and-weaker direction.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Private Block-Diagonal and Kronecker Helpers -/

private lemma isHermitian_kronecker_a {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul]
  rw [mul_comm]
  have ha : star (A i₂ i₁) = A i₁ i₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i₁) i₂
  have hb : star (B j₂ j₁) = B j₁ j₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB j₁) j₂
  rw [ha, hb]

private lemma isHermitian_sum_kronecker_a {ι m n : Type*} [Fintype ι]
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian)
    {B : ι → Matrix n n ℂ} (hB : ∀ i, (B i).IsHermitian) :
    (∑ i, A i ⊗ₖ B i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (isHermitian_kronecker_a (hA i) (hB i)).eq

private lemma posSemidef_sum_kronecker_blockDiag_a {m t r₁ r₂ : ℕ}
    (X : Fin m → Matrix (Fin t) (Fin t) ℂ) (hX : ∀ k, (X k).IsHermitian)
    (A₁ : Fin m → Matrix (Fin r₁) (Fin r₁) ℂ) (hA₁ : ∀ k, (A₁ k).IsHermitian)
    (A₂ : Fin m → Matrix (Fin r₂) (Fin r₂) ℂ) (hA₂ : ∀ k, (A₂ k).IsHermitian) :
    (∑ k : Fin m, X k ⊗ₖ (Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).PosSemidef ↔
      (∑ k : Fin m, X k ⊗ₖ A₁ k).PosSemidef ∧ (∑ k : Fin m, X k ⊗ₖ A₂ k).PosSemidef := by
  let M (k : Fin m) := (Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  have hM (k : Fin m) : (M k).IsHermitian := by
    change ((Matrix.fromBlocks (A₁ k) 0 0 (A₂ k)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, (hA₁ k).eq, (hA₂ k).eq]
  let KM := ∑ k : Fin m, X k ⊗ₖ M k
  let K₁ := ∑ k : Fin m, X k ⊗ₖ A₁ k
  let K₂ := ∑ k : Fin m, X k ⊗ₖ A₂ k
  rw [isHermitian_posSemidef_iff_re_nonneg (isHermitian_sum_kronecker_a hX hM),
    isHermitian_posSemidef_iff_re_nonneg (isHermitian_sum_kronecker_a hX hA₁),
    isHermitian_posSemidef_iff_re_nonneg (isHermitian_sum_kronecker_a hX hA₂)]
  let eProd : (Fin t × Fin r₁) ⊕ (Fin t × Fin r₂) ≃ Fin t × Fin (r₁ + r₂) :=
    (Equiv.prodSumDistrib (Fin t) (Fin r₁) (Fin r₂)).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin t)) finSumFinEquiv)
  have hquad (w : Fin t × Fin (r₁ + r₂) → ℂ) :
      (star w ⬝ᵥ (KM *ᵥ w)).re =
        (star (fun pa ↦ w (eProd (Sum.inl pa))) ⬝ᵥ
          (K₁ *ᵥ fun pa ↦ w (eProd (Sum.inl pa)))).re +
        (star (fun pb ↦ w (eProd (Sum.inr pb))) ⬝ᵥ
          (K₂ *ᵥ fun pb ↦ w (eProd (Sum.inr pb)))).re := by
    have hc : star w ⬝ᵥ (KM *ᵥ w) =
        star (fun pa ↦ w (eProd (Sum.inl pa))) ⬝ᵥ
          (K₁ *ᵥ fun pa ↦ w (eProd (Sum.inl pa))) +
        star (fun pb ↦ w (eProd (Sum.inr pb))) ⬝ᵥ
          (K₂ *ᵥ fun pb ↦ w (eProd (Sum.inr pb))) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← eProd.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun ⟨p, a₁⟩ _ ↦ ?_) (Finset.sum_congr rfl fun ⟨p, b₁⟩ _ ↦ ?_)
      · congr 1; rw [← eProd.sum_comp, Fintype.sum_sum_type]
        have hr : ∑ x : Fin t × Fin r₂,
            KM (eProd (Sum.inl (p, a₁))) (eProd (Sum.inr x)) * w (eProd (Sum.inr x)) = 0 :=
          Finset.sum_eq_zero fun ⟨q, b₂⟩ _ ↦ by simp [KM, M, eProd, Matrix.sum_apply]
        rw [hr, add_zero]
        exact Finset.sum_congr rfl fun ⟨q, a₂⟩ _ ↦ by simp [KM, K₁, M, eProd, Matrix.sum_apply]
      · congr 1; rw [← eProd.sum_comp, Fintype.sum_sum_type]
        have hl : ∑ x : Fin t × Fin r₁,
            KM (eProd (Sum.inr (p, b₁))) (eProd (Sum.inl x)) * w (eProd (Sum.inl x)) = 0 :=
          Finset.sum_eq_zero fun ⟨q, a₂⟩ _ ↦ by simp [KM, M, eProd, Matrix.sum_apply]
        rw [hl, zero_add]
        exact Finset.sum_congr rfl fun ⟨q, b₂⟩ _ ↦ by simp [KM, K₂, M, eProd, Matrix.sum_apply]
    rw [hc, Complex.add_re]
  refine ⟨fun h ↦ ⟨fun w₁ ↦ ?_, fun w₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ w ↦ by rw [hquad w]; exact add_nonneg (h₁ _) (h₂ _)⟩
  · let w : Fin t × Fin (r₁ + r₂) → ℂ := fun x ↦ Sum.elim w₁ 0 (eProd.symm x)
    have hw := h w; rw [hquad w] at hw
    have hw₁ : (fun pa ↦ w (eProd (Sum.inl pa))) = w₁ := funext fun _ ↦ by simp [w]
    have hw₂ : (fun pb ↦ w (eProd (Sum.inr pb))) = 0 := funext fun _ ↦ by simp [w]
    simpa [hw₁, hw₂] using hw
  · let w : Fin t × Fin (r₁ + r₂) → ℂ := fun x ↦ Sum.elim 0 w₂ (eProd.symm x)
    have hw := h w; rw [hquad w] at hw
    have hw₁ : (fun pa ↦ w (eProd (Sum.inl pa))) = 0 := funext fun _ ↦ by simp [w]
    have hw₂ : (fun pb ↦ w (eProd (Sum.inr pb))) = w₂ := funext fun _ ↦ by simp [w]
    simpa [hw₁, hw₂] using hw

private lemma mem_freeSpectrahedralSet_blockDiag_a {d r₁ r₂ s : ℕ}
    (M₁ : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM₁ : ∀ i, (M₁ i).IsHermitian)
    (M₂ : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hM₂ : ∀ i, (M₂ i).IsHermitian)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    A ∈ Matrix.freeSpectrahedralSet
      (fun i ↦ (Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) s ↔
      A ∈ Matrix.freeSpectrahedralSet M₁ s ∧ A ∈ Matrix.freeSpectrahedralSet M₂ s := by
  simp only [Matrix.mem_freeSpectrahedralSet_iff]
  exact posSemidef_sum_kronecker_blockDiag_a
    (fun i ↦ (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ))
    (fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv d s A i).prop)
    M₁ hM₁ M₂ hM₂

private lemma blockDiag_isHermitian_a {d r₁ r₂ : ℕ}
    {M₁ : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ} (hM₁ : ∀ i, (M₁ i).IsHermitian)
    {M₂ : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ} (hM₂ : ∀ i, (M₂ i).IsHermitian) (i : Fin d) :
    ((Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).IsHermitian := by
  change ((Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
  rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_zero, (hM₁ i).eq, (hM₂ i).eq]

private lemma spectrahedralCone_blockDiag_a {d r₁ r₂ : ℕ}
    (M₁ : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM₁ : ∀ i, (M₁ i).IsHermitian)
    (M₂ : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hM₂ : ∀ i, (M₂ i).IsHermitian) :
    ProperCone.spectrahedralCone
        (fun i ↦ (Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm)
        (blockDiag_isHermitian_a hM₁ hM₂) =
      ProperCone.spectrahedralCone M₁ hM₁ ⊓ ProperCone.spectrahedralCone M₂ hM₂ := by
  ext x
  let Ax := Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm x)
  have h1 := mem_freeSpectrahedralSet_blockDiag_a M₁ hM₁ M₂ hM₂ Ax
  rw [mem_freeSpectrahedralSet_one_iff, mem_freeSpectrahedralSet_one_iff,
    mem_freeSpectrahedralSet_one_iff] at h1
  have hx_eq : euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv Ax) = x := by
    simp [Ax]
  simpa [hx_eq, Matrix.mem_spectrahedralCone_iff, ProperCone.mem_spectrahedralCone_iff] using h1

private lemma two_by_two_quad_nonneg {a b γ : ℝ} {z₁ z₂ : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdet : γ ^ 2 ≤ a * b) :
    0 ≤ a * Complex.normSq z₁ + b * Complex.normSq z₂ +
      2 * γ * (z₁.re * z₂.re + z₁.im * z₂.im) := by
  have hcs : (z₁.re * z₂.re + z₁.im * z₂.im) ^ 2 ≤ Complex.normSq z₁ * Complex.normSq z₂ := by
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg (z₁.re * z₂.im - z₁.im * z₂.re)]
  have hsq : (γ * (z₁.re * z₂.re + z₁.im * z₂.im)) ^ 2 ≤
      (a * Complex.normSq z₁) * (b * Complex.normSq z₂) := by
    rw [mul_pow]
    calc γ ^ 2 * (z₁.re * z₂.re + z₁.im * z₂.im) ^ 2
        ≤ (a * b) * (Complex.normSq z₁ * Complex.normSq z₂) :=
          mul_le_mul hdet hcs (sq_nonneg _) (mul_nonneg ha hb)
      _ = (a * Complex.normSq z₁) * (b * Complex.normSq z₂) := by ring
  have hle_rt : |γ * (z₁.re * z₂.re + z₁.im * z₂.im)| ≤
      Real.sqrt ((a * Complex.normSq z₁) * (b * Complex.normSq z₂)) := by
    rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg (mul_nonneg ha (Complex.normSq_nonneg z₁))
      (mul_nonneg hb (Complex.normSq_nonneg z₂))), sq_abs]
    exact hsq
  have habs := abs_le.mp hle_rt
  nlinarith [sq_nonneg (Real.sqrt (a * Complex.normSq z₁) - Real.sqrt (b * Complex.normSq z₂)),
    Real.sq_sqrt (mul_nonneg ha (Complex.normSq_nonneg z₁)),
    Real.sq_sqrt (mul_nonneg hb (Complex.normSq_nonneg z₂)),
    Real.sqrt_mul (mul_nonneg ha (Complex.normSq_nonneg z₁)) (b * Complex.normSq z₂)]

/-! ### The 2×2 Parametrized Block and Scaled Test Points -/

private def antichainBlock (u : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1,
    Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then (u : ℂ) else if p = 1 ∧ q = 1 then -1 else 0,
    Matrix.of fun p q ↦ if p ≠ q then (((1 - u) * (Real.sqrt 2)⁻¹ + u : ℝ) : ℂ) else 0]

private lemma antichainBlock_zero (u : ℝ) :
    antichainBlock u 0 = 1 := rfl

private lemma antichainBlock_one (u : ℝ) :
    antichainBlock u 1 =
      Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then (u : ℂ) else if p = 1 ∧ q = 1 then -1 else 0 :=
  rfl

private lemma antichainBlock_two (u : ℝ) :
    antichainBlock u 2 =
      Matrix.of fun p q ↦ if p ≠ q then (((1 - u) * (Real.sqrt 2)⁻¹ + u : ℝ) : ℂ) else 0 :=
  rfl

private lemma isHermitian_antichainBlock (u : ℝ) :
    ∀ i : Fin 3, (antichainBlock u i).IsHermitian := by
  intro i
  fin_cases i
  · exact Matrix.isHermitian_one
  · ext p q; fin_cases p <;> fin_cases q <;> simp [antichainBlock]
  · ext p q; fin_cases p <;> fin_cases q <;> simp [antichainBlock]

private lemma circularCone_le_spectrahedralCone_antichainBlock {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    circularCone ≤
      ProperCone.spectrahedralCone (antichainBlock u) (isHermitian_antichainBlock u) := by
  let K : selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))) :=
    canonicalTupleGen (antichainBlock u) (isHermitian_antichainBlock u)
  have hK_coord (i : Fin 3) :
      (coordHermMatrixEquiv 3 2 K i : Matrix (Fin 2) (Fin 2) ℂ) = antichainBlock u i :=
    coordHermMatrixEquiv_canonicalTupleGen (antichainBlock u) (isHermitian_antichainBlock u) i
  have hK_lrg : K ∈ (largestOver circularCone isRegular_circularCone).cone 2 := by
    rw [mem_largestOver_cone_iff]
    intro v
    rw [mem_circularCone_iff]
    simp_rw [hK_coord]
    have h0 : (star v ⬝ᵥ (antichainBlock u 0 *ᵥ v)).re =
        Complex.normSq (v 0) + Complex.normSq (v 1) := by
      simp [antichainBlock, dotProduct, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]
    have h1 : (star v ⬝ᵥ (antichainBlock u 1 *ᵥ v)).re =
        u * Complex.normSq (v 0) - Complex.normSq (v 1) := by
      simp [antichainBlock, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply,
        Complex.mul_re]
      ring
    let c : ℝ := (1 - u) * (Real.sqrt 2)⁻¹ + u
    have h2 : (star v ⬝ᵥ (antichainBlock u 2 *ᵥ v)).re =
        2 * c * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) := by
      simp [antichainBlock, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re, c]
      have hsq : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hsq]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    change 0 ≤ (star v ⬝ᵥ (antichainBlock u 0 *ᵥ v)).re ∧
      (star v ⬝ᵥ (antichainBlock u 1 *ᵥ v)).re ^ 2 +
        (star v ⬝ᵥ (antichainBlock u 2 *ᵥ v)).re ^ 2 ≤
      (star v ⬝ᵥ (antichainBlock u 0 *ᵥ v)).re ^ 2
    rw [h0, h1, h2]
    refine ⟨add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), ?_⟩
    let a : ℝ := Complex.normSq (v 0)
    let b : ℝ := Complex.normSq (v 1)
    let p : ℝ := (v 0).re * (v 1).re + (v 0).im * (v 1).im
    have ha : 0 ≤ a := Complex.normSq_nonneg _
    have hb : 0 ≤ b := Complex.normSq_nonneg _
    have hcs : p ^ 2 ≤ a * b := by
      dsimp only [p, a, b]; simp only [Complex.normSq_apply]
      nlinarith [sq_nonneg ((v 0).re * (v 1).im - (v 0).im * (v 1).re)]
    have hx_mem : WithLp.toLp 2 ![a + b, -b, 2 * (Real.sqrt 2)⁻¹ * p] ∈ circularCone := by
      rw [mem_circularCone_iff]
      refine ⟨by change 0 ≤ a + b; linarith, ?_⟩
      change (-b) ^ 2 + (2 * (Real.sqrt 2)⁻¹ * p) ^ 2 ≤ (a + b) ^ 2
      have hinv : (2 * (Real.sqrt 2)⁻¹) ^ 2 = 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hsqp : (2 * (Real.sqrt 2)⁻¹ * p) ^ 2 = 2 * p ^ 2 := by rw [mul_pow, hinv]
      rw [hsqp]; nlinarith [sq_nonneg a]
    have hy_mem : WithLp.toLp 2 ![a + b, a - b, 2 * p] ∈ circularCone := by
      rw [mem_circularCone_iff]
      refine ⟨by change 0 ≤ a + b; linarith, ?_⟩
      change (a - b) ^ 2 + (2 * p) ^ 2 ≤ (a + b) ^ 2
      nlinarith
    have hconv : (1 - u) • WithLp.toLp 2 ![a + b, -b, 2 * (Real.sqrt 2)⁻¹ * p] +
        u • WithLp.toLp 2 ![a + b, a - b, 2 * p] ∈ circularCone :=
      circularCone.convex hx_mem hy_mem (sub_nonneg.mpr hu1) hu0 (by ring)
    have hcomb : (1 - u) • WithLp.toLp 2 ![a + b, -b, 2 * (Real.sqrt 2)⁻¹ * p] +
        u • WithLp.toLp 2 ![a + b, a - b, 2 * p] =
        WithLp.toLp 2 ![a + b, u * a - b, 2 * c * p] := by
      apply (WithLp.ext_iff 2).mpr; ext i; fin_cases i
      · simp; ring
      · simp; ring
      · simp [c]; ring
    rw [hcomb, mem_circularCone_iff] at hconv
    exact hconv.2
  have hsub := (circularCone_subset_spectrahedralCone_iff_mem_largestOver K).mpr hK_lrg
  intro x hx
  have hxm := hsub hx
  simp_rw [hK_coord] at hxm
  exact ProperCone.mem_spectrahedralCone_iff.mpr (Matrix.mem_spectrahedralCone_iff.mp hxm)

/-- Scaled level-2 test point `(t I_2, s A_1, A_2)` with `s ∈ {1, -1}`. -/
private def scaledCircularTest (t s : ℝ) :
    selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))) :=
  (coordHermMatrixEquiv 3 2).symm fun i ↦
    if i = 0 then
      ⟨(t : ℂ) • 1, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]⟩
    else if i = 1 then
      ⟨Matrix.of fun p q ↦ if p = 1 ∧ q = 1 then (s : ℂ) else 0, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        ext p q; fin_cases p <;> fin_cases q <;> simp⟩
    else
      ⟨Matrix.of fun p q ↦ if p ≠ q then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        ext p q; fin_cases p <;> fin_cases q <;> simp⟩

private lemma scaledCircularTest_coord_zero (t s : ℝ) :
    (coordHermMatrixEquiv 3 2 (scaledCircularTest t s) 0 : Matrix (Fin 2) (Fin 2) ℂ) =
      (t : ℂ) • 1 := by
  simp [scaledCircularTest]

private lemma scaledCircularTest_coord_one (t s : ℝ) :
    (coordHermMatrixEquiv 3 2 (scaledCircularTest t s) 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun p q ↦ if p = 1 ∧ q = 1 then (s : ℂ) else 0 := by
  simp [scaledCircularTest]

private lemma scaledCircularTest_coord_two (t s : ℝ) :
    (coordHermMatrixEquiv 3 2 (scaledCircularTest t s) 2 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun p q ↦ if p ≠ q then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  simp [scaledCircularTest]

private lemma scaledCircularTest_mem_regPolyCone {r : ℕ} (hr : 3 ≤ r) {t s : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : regPolyScale r ≤ t) :
    scaledCircularTest t s ∈ (largestOver (regPolyCone r) (isRegular_regPolyCone hr)).cone 2 := by
  rw [mem_largestOver_cone_iff]
  intro v
  refine mem_regPolyCone_of_scale_mul_sqrt_le hr ?_
  change regPolyScale r * Real.sqrt
      ((star v ⬝ᵥ ((coordHermMatrixEquiv 3 2 (scaledCircularTest t s) 1 :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re ^ 2 +
        (star v ⬝ᵥ ((coordHermMatrixEquiv 3 2 (scaledCircularTest t s) 2 :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re ^ 2) ≤
    (star v ⬝ᵥ ((coordHermMatrixEquiv 3 2 (scaledCircularTest t s) 0 :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re
  rw [scaledCircularTest_coord_zero, scaledCircularTest_coord_one, scaledCircularTest_coord_two]
  have h0 : (star v ⬝ᵥ (((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v)).re =
      t * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]
  have h1 : (star v ⬝ᵥ ((Matrix.of fun p q : Fin 2 ↦
      if p = 1 ∧ q = 1 then (s : ℂ) else 0) *ᵥ v)).re = s * Complex.normSq (v 1) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]
    ring
  have h2 : (star v ⬝ᵥ ((Matrix.of fun p q : Fin 2 ↦
      if p ≠ q then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *ᵥ v)).re =
      2 * (Real.sqrt 2)⁻¹ * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re]
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [h0, h1, h2]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hinv_sq : (2 * (Real.sqrt 2)⁻¹) ^ 2 = 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcs : ((v 0).re * (v 1).re + (v 0).im * (v 1).im) ^ 2 ≤
      Complex.normSq (v 0) * Complex.normSq (v 1) := by
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg ((v 0).re * (v 1).im - (v 0).im * (v 1).re)]
  have hsqrt_le : Real.sqrt ((s * Complex.normSq (v 1)) ^ 2 +
      (2 * (Real.sqrt 2)⁻¹ * ((v 0).re * (v 1).re + (v 0).im * (v 1).im)) ^ 2) ≤
      Complex.normSq (v 0) + Complex.normSq (v 1) := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), ?_⟩
    rw [mul_pow, hs_sq, one_mul, mul_pow, hinv_sq]
    nlinarith [sq_nonneg (Complex.normSq (v 0))]
  calc regPolyScale r * Real.sqrt _
      ≤ regPolyScale r * (Complex.normSq (v 0) + Complex.normSq (v 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (regPolyScale_pos hr).le
    _ ≤ t * (Complex.normSq (v 0) + Complex.normSq (v 1)) :=
        mul_le_mul_of_nonneg_right ht
          (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-- Exact threshold $\theta(u) = \frac{1 + \sqrt{1 + 2 c(u)^2}}{2}$ where
$c(u) = (1 - u)/\sqrt{2} + u$. -/
private def antichainThresh (u : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 2 * ((1 - u) * (Real.sqrt 2)⁻¹ + u) ^ 2)) / 2

private lemma antichainThresh_strictMono : StrictMonoOn antichainThresh (Set.Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  dsimp only [antichainThresh]
  have hsq2_lt : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right
    rw [Real.lt_sqrt zero_le_one]; norm_num
  let c (u : ℝ) : ℝ := (1 - u) * (Real.sqrt 2)⁻¹ + u
  have hc1_pos : 0 < c u₁ := by
    dsimp only [c]
    have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := by positivity
    nlinarith [hu₁.1, hu₁.2]
  have hc_lt : c u₁ < c u₂ := by
    dsimp only [c]
    have hdiff : c u₂ - c u₁ = (u₂ - u₁) * (1 - (Real.sqrt 2)⁻¹) := by dsimp only [c]; ring
    nlinarith
  have hsq_lt : 1 + 2 * (c u₁) ^ 2 < 1 + 2 * (c u₂) ^ 2 := by nlinarith
  have hrt_lt : Real.sqrt (1 + 2 * (c u₁) ^ 2) < Real.sqrt (1 + 2 * (c u₂) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hsq_lt
  linarith

private lemma antichainThresh_zero_gt : (6 / 5 : ℝ) < antichainThresh 0 := by
  dsimp only [antichainThresh]
  have hsq : 2 * ((1 - (0 : ℝ)) * (Real.sqrt 2)⁻¹ + 0) ^ 2 = 1 := by
    simp only [sub_zero, one_mul, add_zero, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsq]
  have hrt : (7 / 5 : ℝ) < Real.sqrt (1 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma scaledCircularTest_pos_mem_antichainBlock_iff {u t : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
    (ht : 1 ≤ t) :
    scaledCircularTest t 1 ∈ Matrix.freeSpectrahedralSet (antichainBlock u) 2 ↔
      antichainThresh u ≤ t := by
  let c : ℝ := (1 - u) * (Real.sqrt 2)⁻¹ + u
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ i : Fin 3, (coordHermMatrixEquiv 3 2 (scaledCircularTest t 1) i : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      antichainBlock u i
  rw [Matrix.mem_freeSpectrahedralSet_iff]
  change M.PosSemidef ↔ antichainThresh u ≤ t
  have hM_herm : M.IsHermitian := isHermitian_sum_kronecker_a
    (fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (coordHermMatrixEquiv 3 2 (scaledCircularTest t 1) i).prop)
    (isHermitian_antichainBlock u)
  rw [isHermitian_posSemidef_iff_re_nonneg hM_herm]
  have hquad (w : Fin 2 × Fin 2 → ℂ) :
      (star w ⬝ᵥ (M *ᵥ w)).re =
        (t * Complex.normSq (w (0, 0)) + (t - 1) * Complex.normSq (w (1, 1)) +
          2 * (c * (Real.sqrt 2)⁻¹) *
            ((w (0, 0)).re * (w (1, 1)).re + (w (0, 0)).im * (w (1, 1)).im)) +
        (t * Complex.normSq (w (0, 1)) + (t + u) * Complex.normSq (w (1, 0)) +
          2 * (c * (Real.sqrt 2)⁻¹) *
            ((w (0, 1)).re * (w (1, 0)).re + (w (0, 1)).im * (w (1, 0)).im)) := by
    dsimp only [M]
    rw [Fin.sum_univ_three, scaledCircularTest_coord_zero, scaledCircularTest_coord_one,
      scaledCircularTest_coord_two, antichainBlock_zero, antichainBlock_one, antichainBlock_two]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def, Fin.isValue, ne_eq,
      (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
      not_false_eq_true, not_true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, Complex.add_re,
      Complex.mul_re, Complex.neg_re, Complex.add_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply, c]
    ring
  have hcsq : (c * (Real.sqrt 2)⁻¹) ^ 2 = c ^ 2 / 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  have hthresh_iff : antichainThresh u ≤ t ↔ c ^ 2 / 2 ≤ t * (t - 1) := by
    dsimp only [antichainThresh]
    have h2t : 0 ≤ 2 * t - 1 := by linarith
    constructor
    · intro hle
      have h1 : Real.sqrt (1 + 2 * c ^ 2) ≤ 2 * t - 1 := by linarith
      have hsq := (Real.sqrt_le_iff.mp h1).2
      linarith
    · intro hle
      have h1 : Real.sqrt (1 + 2 * c ^ 2) ≤ 2 * t - 1 :=
        Real.sqrt_le_iff.mpr ⟨h2t, by linarith⟩
      linarith
  rw [hthresh_iff]
  constructor
  · intro hall
    let γ : ℝ := c * (Real.sqrt 2)⁻¹
    let w : Fin 2 × Fin 2 → ℂ := fun p ↦
      if p = (0, 0) then (γ : ℂ)
      else if p = (1, 1) then ((-t : ℝ) : ℂ) else 0
    have hw := hall w
    rw [hquad w] at hw
    have hw_eval : (t * Complex.normSq (w (0, 0)) + (t - 1) * Complex.normSq (w (1, 1)) +
          2 * γ * ((w (0, 0)).re * (w (1, 1)).re + (w (0, 0)).im * (w (1, 1)).im)) +
        (t * Complex.normSq (w (0, 1)) + (t + u) * Complex.normSq (w (1, 0)) +
          2 * γ * ((w (0, 1)).re * (w (1, 0)).re + (w (0, 1)).im * (w (1, 0)).im)) =
        t * (t * (t - 1) - γ ^ 2) := by
      simp [w, Complex.normSq_ofReal]
      ring
    change 0 ≤ (t * Complex.normSq (w (0, 0)) + (t - 1) * Complex.normSq (w (1, 1)) +
          2 * γ * ((w (0, 0)).re * (w (1, 1)).re + (w (0, 0)).im * (w (1, 1)).im)) +
        (t * Complex.normSq (w (0, 1)) + (t + u) * Complex.normSq (w (1, 0)) +
          2 * γ * ((w (0, 1)).re * (w (1, 0)).re + (w (0, 1)).im * (w (1, 0)).im)) at hw
    rw [hw_eval] at hw
    have hγ_sq : γ ^ 2 = c ^ 2 / 2 := hcsq
    rw [hγ_sq] at hw
    nlinarith
  · intro hle w
    rw [hquad w]
    have h1 := two_by_two_quad_nonneg (a := t) (b := t - 1) (γ := c * (Real.sqrt 2)⁻¹)
      (z₁ := w (0, 0)) (z₂ := w (1, 1)) (by linarith) (by linarith) (by rw [hcsq]; exact hle)
    have h2 := two_by_two_quad_nonneg (a := t) (b := t + u) (γ := c * (Real.sqrt 2)⁻¹)
      (z₁ := w (0, 1)) (z₂ := w (1, 0)) (by linarith) (by linarith) (by rw [hcsq]; nlinarith)
    linarith

private lemma scaledCircularTest_neg_mem_antichainBlock {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4)
    (ht : 1 ≤ t) :
    scaledCircularTest t (-1) ∈ Matrix.freeSpectrahedralSet (antichainBlock u) 2 := by
  let c : ℝ := (1 - u) * (Real.sqrt 2)⁻¹ + u
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ i : Fin 3, (coordHermMatrixEquiv 3 2 (scaledCircularTest t (-1)) i :
        Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ antichainBlock u i
  rw [Matrix.mem_freeSpectrahedralSet_iff]
  change M.PosSemidef
  have hM_herm : M.IsHermitian := isHermitian_sum_kronecker_a
    (fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (coordHermMatrixEquiv 3 2 (scaledCircularTest t (-1)) i).prop)
    (isHermitian_antichainBlock u)
  rw [isHermitian_posSemidef_iff_re_nonneg hM_herm]
  intro w
  have hquad :
      (star w ⬝ᵥ (M *ᵥ w)).re =
        (t * Complex.normSq (w (0, 0)) + (t + 1) * Complex.normSq (w (1, 1)) +
          2 * (c * (Real.sqrt 2)⁻¹) *
            ((w (0, 0)).re * (w (1, 1)).re + (w (0, 0)).im * (w (1, 1)).im)) +
        (t * Complex.normSq (w (0, 1)) + (t - u) * Complex.normSq (w (1, 0)) +
          2 * (c * (Real.sqrt 2)⁻¹) *
            ((w (0, 1)).re * (w (1, 0)).re + (w (0, 1)).im * (w (1, 0)).im)) := by
    dsimp only [M]
    rw [Fin.sum_univ_three, scaledCircularTest_coord_zero, scaledCircularTest_coord_one,
      scaledCircularTest_coord_two, antichainBlock_zero, antichainBlock_one, antichainBlock_two]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def, Fin.isValue, ne_eq,
      (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
      not_false_eq_true, not_true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      zero_mul, mul_zero, mul_one, add_zero, zero_add, Complex.add_re,
      Complex.mul_re, Complex.neg_re, Complex.add_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply, c]
    ring
  rw [hquad]
  have hcsq : (c * (Real.sqrt 2)⁻¹) ^ 2 ≤ 3 / 4 := by
    have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
    have hinv_nn : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hc_le : c ≤ 1 := by dsimp only [c]; nlinarith
    have hc_nn : 0 ≤ c := by dsimp only [c]; nlinarith
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have h1 := two_by_two_quad_nonneg (a := t) (b := t + 1) (γ := c * (Real.sqrt 2)⁻¹)
    (z₁ := w (0, 0)) (z₂ := w (1, 1)) (by linarith) (by linarith) (by nlinarith)
  have h2 := two_by_two_quad_nonneg (a := t) (b := t - u) (γ := c * (Real.sqrt 2)⁻¹)
    (z₁ := w (0, 1)) (z₂ := w (1, 0)) (by linarith) (by linarith) (by nlinarith)
  linarith

private lemma not_mem_sanyalLmi_scaledNeg_of_close {r : ℕ} (hr : 3 ≤ r) (hodd : Odd r) :
    ∃ t : ℝ, 1 < t ∧ t < 6 / 5 ∧
      scaledCircularTest t (-1) ∉
        (freeSpectrahedron (sanyalLmi r (by omega)) (isHermitian_sanyalLmi (by omega))
          ((spectrahedralCone_sanyalLmi hr hodd).symm ▸ isRegular_circularCone)).cone 2 := by
  let S := freeSpectrahedron (sanyalLmi r (by omega)) (isHermitian_sanyalLmi (by omega))
    ((spectrahedralCone_sanyalLmi hr hodd).symm ▸ isRegular_circularCone)
  have h1_not : scaledCircularTest 1 (-1) ∉ S.cone 2 := by
    intro hmem
    let N' : Fin 3 → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
      ![sanyalLmi r (by omega) 0, -sanyalLmi r (by omega) 1, sanyalLmi r (by omega) 2]
    have hN' : ∀ i : Fin 3, (N' i).IsHermitian := by
      intro i; fin_cases i
      · exact isHermitian_sanyalLmi (by omega) 0
      · exact (isHermitian_sanyalLmi (by omega) 1).neg
      · exact isHermitian_sanyalLmi (by omega) 2
    have hN'_cone : ProperCone.spectrahedralCone N' hN' = circularCone := by
      ext x
      let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1, x.ofLp 2]
      have hy_sum : ∑ i : Fin 3, (x.ofLp i : ℂ) • N' i =
          ∑ i : Fin 3, (y.ofLp i : ℂ) • sanyalLmi r (by omega) i := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp [N', y, smul_neg, neg_smul]
      rw [ProperCone.mem_spectrahedralCone_iff, hy_sum,
        ← ProperCone.mem_spectrahedralCone_iff (hM := isHermitian_sanyalLmi (by omega)),
        spectrahedralCone_sanyalLmi hr hodd, mem_circularCone_iff, mem_circularCone_iff]
      simp [y]
    let S' := freeSpectrahedron N' hN' (hN'_cone.symm ▸ isRegular_circularCone)
    have hns : nonSpecCircularPoint ∈ S'.cone 2 := by
      rw [mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff, Fin.sum_univ_three]
      rw [mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff,
        Fin.sum_univ_three] at hmem
      have hN'0 : N' 0 = sanyalLmi r (by omega) 0 := rfl
      have hN'1 : N' 1 = -sanyalLmi r (by omega) 1 := rfl
      have hN'2 : N' 2 = sanyalLmi r (by omega) 2 := rfl
      have heq : (coordHermMatrixEquiv 3 2 nonSpecCircularPoint 0 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            N' 0 +
          (coordHermMatrixEquiv 3 2 nonSpecCircularPoint 1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ N' 1 +
          (coordHermMatrixEquiv 3 2 nonSpecCircularPoint 2 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ N' 2 =
          (coordHermMatrixEquiv 3 2 (scaledCircularTest 1 (-1)) 0 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            sanyalLmi r (by omega) 0 +
          (coordHermMatrixEquiv 3 2 (scaledCircularTest 1 (-1)) 1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            sanyalLmi r (by omega) 1 +
          (coordHermMatrixEquiv 3 2 (scaledCircularTest 1 (-1)) 2 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            sanyalLmi r (by omega) 2 := by
        rw [nonSpecCircularPoint_coord_zero, nonSpecCircularPoint_coord_one,
          nonSpecCircularPoint_coord_two, scaledCircularTest_coord_zero,
          scaledCircularTest_coord_one, scaledCircularTest_coord_two, hN'0, hN'1, hN'2]
        ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
        simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.of_apply, Matrix.neg_apply,
          Complex.ofReal_one, one_smul, Complex.ofReal_neg]
        split_ifs <;> ring
      rw [heq]; exact hmem
    exact nonSpecCircularPoint_not_mem_freeSpectrahedron S'
      (isFreeSpectrahedron_freeSpectrahedron _ _ _)
      (by rw [levelOne_freeSpectrahedron, hN'_cone]) hns
  have hcont : Continuous (fun t : ℝ ↦ scaledCircularTest t (-1)) := by
    let E₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 3))) :=
      (coordHermMatrixEquiv 3 2).symm fun i ↦
        if i = 0 then ⟨1, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; simp⟩
        else 0
    have haff : (fun t : ℝ ↦ scaledCircularTest t (-1)) =
        fun t : ℝ ↦ scaledCircularTest 0 (-1) + t • E₀ := by
      funext t
      apply (coordHermMatrixEquiv 3 2).injective
      ext i p q
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, AddSubgroup.coe_add,
        selfAdjoint.val_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      fin_cases i
      · change (coordHermMatrixEquiv 3 2 (scaledCircularTest t (-1)) 0 :
            Matrix (Fin 2) (Fin 2) ℂ) p q =
          (coordHermMatrixEquiv 3 2 (scaledCircularTest 0 (-1)) 0 :
            Matrix (Fin 2) (Fin 2) ℂ) p q +
          (t : ℂ) * (coordHermMatrixEquiv 3 2 E₀ 0 : Matrix (Fin 2) (Fin 2) ℂ) p q
        rw [scaledCircularTest_coord_zero, scaledCircularTest_coord_zero]
        have hE0 : (coordHermMatrixEquiv 3 2 E₀ 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp [E₀]
        rw [hE0]; simp
      · change (coordHermMatrixEquiv 3 2 (scaledCircularTest t (-1)) 1 :
            Matrix (Fin 2) (Fin 2) ℂ) p q =
          (coordHermMatrixEquiv 3 2 (scaledCircularTest 0 (-1)) 1 :
            Matrix (Fin 2) (Fin 2) ℂ) p q +
          (t : ℂ) * (coordHermMatrixEquiv 3 2 E₀ 1 : Matrix (Fin 2) (Fin 2) ℂ) p q
        rw [scaledCircularTest_coord_one, scaledCircularTest_coord_one]
        have hE1 : (coordHermMatrixEquiv 3 2 E₀ 1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by simp [E₀]
        rw [hE1]; simp
      · change (coordHermMatrixEquiv 3 2 (scaledCircularTest t (-1)) 2 :
            Matrix (Fin 2) (Fin 2) ℂ) p q =
          (coordHermMatrixEquiv 3 2 (scaledCircularTest 0 (-1)) 2 :
            Matrix (Fin 2) (Fin 2) ℂ) p q +
          (t : ℂ) * (coordHermMatrixEquiv 3 2 E₀ 2 : Matrix (Fin 2) (Fin 2) ℂ) p q
        rw [scaledCircularTest_coord_two, scaledCircularTest_coord_two]
        have hE2 : (coordHermMatrixEquiv 3 2 E₀ 2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by simp [E₀]
        rw [hE2]; simp
    rw [haff]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun t : ℝ ↦ scaledCircularTest t (-1)) ⁻¹' ((S.cone 2 : Set _)ᶜ)) :=
    (S.cone 2).isClosed.isOpen_compl.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1_not
  let t : ℝ := 1 + min (ε / 2) (1 / 10)
  refine ⟨t, by dsimp only [t]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 10)],
    by dsimp only [t]; linarith [min_le_right (ε / 2) (1 / 10)], ?_⟩
  exact hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have hpos : 0 < min (ε / 2) (1 / 10) := lt_min (half_pos hε) (by norm_num)
    have hle : min (ε / 2) (1 / 10) ≤ ε / 2 := min_le_left _ _
    dsimp only [t]; rw [add_sub_cancel_left, abs_of_pos hpos]; linarith)

/-! ### Pairwise-Incomparable Antichain Theorem -/

/-- **Pairwise-incomparable LMI antichain**: there exists an infinite sequence of Hermitian matrix
tuples `(M k)` all defining `circularCone` such that for all distinct `j ≠ k`, neither `M k` arises
from `M j` nor `M j` arises from `M k` by sums of matrix compressions. In particular, no term is
a sum of compressions of the previous one, and none gives rise to the previous one by sums of
compressions. -/
theorem exists_antichain_lmi_sequence_circularCone :
    ∃ (r : ℕ → ℕ)
      (M : ∀ k : ℕ, Fin 3 → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (hM : ∀ k i, (M k i).IsHermitian),
      (∀ k, (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular) ∧
      (∀ k, ProperCone.spectrahedralCone (M k) (hM k) = circularCone) ∧
      (∀ j k : ℕ, j ≠ k →
        ¬ ∃ (m : ℕ) (V : Fin m → Matrix (Fin (r j)) (Fin (r k)) ℂ),
          ∀ i : Fin 3, ∑ l : Fin m, (V l)ᴴ * M j i * V l = M k i) := by
  classical
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) / (4 * ((k : ℝ) + 1))
  have hu_mem (k : ℕ) : 0 ≤ u k ∧ u k < 1 / 4 := by
    dsimp only [u]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu_strict : StrictMono u := by
    intro a b hab
    dsimp only [u]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hab' : (a : ℝ) < b := Nat.cast_lt.mpr hab
    nlinarith
  let r0_ex := exists_odd_regPolyScale_le (ε := 1 / 5) (by norm_num)
  let nextR' (r : ℕ) (hr : 3 ≤ r) (hodd : Odd r) :
      { r' : ℕ // 3 ≤ r' ∧ Odd r' ∧ regPolyScale r' ≤ regPolyScale r ∧
        ∃ t : ℝ, 1 < t ∧ t < 6 / 5 ∧ regPolyScale r' ≤ t ∧
          scaledCircularTest t (-1) ∉
            (freeSpectrahedron (sanyalLmi r (by omega)) (isHermitian_sanyalLmi (by omega))
              ((spectrahedralCone_sanyalLmi hr hodd).symm ▸ isRegular_circularCone)).cone 2 } := by
    have ht_ex := not_mem_sanyalLmi_scaledNeg_of_close hr hodd
    let t := ht_ex.choose
    have ht1 : 1 < t := ht_ex.choose_spec.1
    have ht2 : t < 6 / 5 := ht_ex.choose_spec.2.1
    have ht_not := ht_ex.choose_spec.2.2
    have hsc_gt1 : 1 < regPolyScale r := one_lt_regPolyScale hr
    have hε : 0 < min (t - 1) (regPolyScale r - 1) := lt_min (by linarith) (by linarith)
    have hr'_ex := exists_odd_regPolyScale_le hε
    refine ⟨hr'_ex.choose, hr'_ex.choose_spec.1, hr'_ex.choose_spec.2.1,
      by linarith [hr'_ex.choose_spec.2.2, min_le_right (t - 1) (regPolyScale r - 1)],
      t, ht1, ht2,
      by linarith [hr'_ex.choose_spec.2.2, min_le_left (t - 1) (regPolyScale r - 1)], ht_not⟩
  let rState' : ℕ → { r : ℕ // 3 ≤ r ∧ Odd r ∧ regPolyScale r ≤ 6 / 5 } :=
    Nat.rec
      ⟨r0_ex.choose, r0_ex.choose_spec.1, r0_ex.choose_spec.2.1,
        by linarith [r0_ex.choose_spec.2.2]⟩
      fun _ st ↦
        let nxt := nextR' st.1 st.2.1 st.2.2.1
        ⟨nxt.1, nxt.2.1, nxt.2.2.1, by
          obtain ⟨t, _, ht2, hsc, _⟩ := nxt.2.2.2.2; linarith⟩
  let rN (k : ℕ) : ℕ := (rState' k).1
  have hrN3 (k : ℕ) : 3 ≤ rN k := (rState' k).2.1
  have hrN2 (k : ℕ) : 2 ≤ rN k := le_trans (by norm_num) (hrN3 k)
  have hrNodd (k : ℕ) : Odd (rN k) := (rState' k).2.2.1
  have hrN_scale (k : ℕ) : regPolyScale (rN k) ≤ 6 / 5 := (rState' k).2.2.2
  have hrN_anti : Antitone fun k ↦ regPolyScale (rN k) :=
    antitone_nat_of_succ_le fun k ↦ (nextR' (rState' k).1 (rState' k).2.1 (rState' k).2.2.1).2.2.2.1
  have hstep_neg' (k : ℕ) :
      ∃ t : ℝ, 1 < t ∧ t < 6 / 5 ∧ regPolyScale (rN (k + 1)) ≤ t ∧
        scaledCircularTest t (-1) ∉
          (freeSpectrahedron (sanyalLmi (rN k) (hrN2 k))
            (isHermitian_sanyalLmi (hrN2 k))
            ((spectrahedralCone_sanyalLmi (hrN3 k) (hrNodd k)).symm ▸
              isRegular_circularCone)).cone 2 :=
    (nextR' (rState' k).1 (rState' k).2.1 (rState' k).2.2.1).2.2.2.2
  let M : ∀ k : ℕ, Fin 3 → Matrix (Fin ((rN k - 1) + 2)) (Fin ((rN k - 1) + 2)) ℂ := fun k i ↦
    (Matrix.fromBlocks (sanyalLmi (rN k) (hrN2 k) i) 0 0 (antichainBlock (u k) i)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hM (k : ℕ) (i : Fin 3) : (M k i).IsHermitian :=
    blockDiag_isHermitian_a (isHermitian_sanyalLmi (hrN2 k)) (isHermitian_antichainBlock (u k)) i
  have hMC (k : ℕ) : ProperCone.spectrahedralCone (M k) (hM k) = circularCone := by
    rw [spectrahedralCone_blockDiag_a (sanyalLmi (rN k) (hrN2 k)) (isHermitian_sanyalLmi (hrN2 k))
      (antichainBlock (u k)) (isHermitian_antichainBlock (u k)),
      spectrahedralCone_sanyalLmi (hrN3 k) (hrNodd k)]
    exact inf_eq_left.mpr (circularCone_le_spectrahedralCone_antichainBlock (hu_mem k).1
      (by linarith [(hu_mem k).2]))
  have hRegM (k : ℕ) : (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular :=
    (hMC k).symm ▸ isRegular_circularCone
  refine ⟨fun k ↦ (rN k - 1) + 2, M, hM, hRegM, hMC, ?_⟩
  intro j k hjk hkraus
  have hle : freeSpectrahedron (M j) (hM j) (hRegM j) ≤
      freeSpectrahedron (M k) (hM k) (hRegM k) :=
    (freeSpectrahedron_le_iff_exists_kraus (M j) (hM j) (hRegM j)
      (M k) (hM k) (hRegM k)).mpr hkraus
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · let t := antichainThresh (u j)
    have ht_gt : 6 / 5 < t := by
      have h0 := antichainThresh_zero_gt
      rcases eq_or_lt_of_le (hu_mem j).1 with h0eq | hpos
      · dsimp only [t]; rwa [← h0eq]
      · exact lt_trans h0 (antichainThresh_strictMono ⟨le_rfl, zero_le_one⟩
          ⟨(hu_mem j).1, by linarith [(hu_mem j).2]⟩ hpos)
    have ht_lt : t < antichainThresh (u k) :=
      antichainThresh_strictMono ⟨(hu_mem j).1, by linarith [(hu_mem j).2]⟩
        ⟨(hu_mem k).1, by linarith [(hu_mem k).2]⟩ (hu_strict hlt)
    have hmem_j : scaledCircularTest t 1 ∈ (freeSpectrahedron (M j) (hM j) (hRegM j)).cone 2 := by
      rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag_a _
        (isHermitian_sanyalLmi (hrN2 j)) _ (isHermitian_antichainBlock (u j))]
      refine ⟨?_, ?_⟩
      · have h1 := scaledCircularTest_mem_regPolyCone (hrN3 j) (Or.inl rfl)
          (le_trans (hrN_scale j) ht_gt.le)
        exact mem_freeSpectrahedron_cone_iff.mp
          (largestOver_regPolyCone_le_freeSpectrahedron_sanyalLmi (hrN3 j) (hrNodd j) 2 h1)
      · exact (scaledCircularTest_pos_mem_antichainBlock_iff (hu_mem j).1
          (by linarith [(hu_mem j).2]) (by linarith)).mpr le_rfl
    have hmem_k := hle 2 hmem_j
    rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag_a _
      (isHermitian_sanyalLmi (hrN2 k)) _ (isHermitian_antichainBlock (u k))] at hmem_k
    have hge := (scaledCircularTest_pos_mem_antichainBlock_iff (hu_mem k).1
      (by linarith [(hu_mem k).2]) (by linarith)).mp hmem_k.2
    linarith
  · obtain ⟨t, ht1, _, hrk1_le, hnot_k⟩ := hstep_neg' k
    have hmem_j : scaledCircularTest t (-1) ∈
        (freeSpectrahedron (M j) (hM j) (hRegM j)).cone 2 := by
      rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag_a _
        (isHermitian_sanyalLmi (hrN2 j)) _ (isHermitian_antichainBlock (u j))]
      refine ⟨?_, ?_⟩
      · have hrj_le : regPolyScale (rN j) ≤ t :=
          le_trans (hrN_anti (Nat.succ_le_of_lt hgt)) hrk1_le
        have h1 := scaledCircularTest_mem_regPolyCone (hrN3 j) (Or.inr rfl) hrj_le
        exact mem_freeSpectrahedron_cone_iff.mp
          (largestOver_regPolyCone_le_freeSpectrahedron_sanyalLmi (hrN3 j) (hrNodd j) 2 h1)
      · exact scaledCircularTest_neg_mem_antichainBlock (hu_mem j).1 (hu_mem j).2.le ht1.le
    have hmem_k := hle 2 hmem_j
    rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag_a _
      (isHermitian_sanyalLmi (hrN2 k)) _ (isHermitian_antichainBlock (u k))] at hmem_k
    exact hnot_k (mem_freeSpectrahedron_cone_iff.mpr hmem_k.1)

end Papers.arxiv_2301_11054

end
