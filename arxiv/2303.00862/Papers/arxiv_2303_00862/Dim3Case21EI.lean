module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.BlockNormalForm
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.DeltaTrace
public import Papers.arxiv_2303_00862.Dim2Classification
public import Papers.arxiv_2303_00862.RankOneModels
public import Papers.arxiv_2303_00862.RankOneOrder
public import Papers.arxiv_2303_00862.TraceGroup
public import Papers.arxiv_2303_00862.TraceOrbits

import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00862.RankOneAutomorphisms

/-!
# Three-Dimensional Classification: Subcases `(I₂, O₁)` and `(I₂, E₁)`

Formalization of Section 4.2 subcases `Δ(A) = (I₂, O₁)` and `Δ(A) = (I₂, E₁)` (`B_{3,8}..B_{3,15}`)
of Calderón Martín, Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras*
(`arXiv:2303.00862v1`, lines 1331–1432 and 1572–1629), together with the invertibility condition
typo witness for line 1346, proved under standard Lean axioms.

## Source correspondence & errata

- `main.tex` (`arXiv:2303.00862v1`, Section 4.2):
  - Subcase `(I₂, O₁)` (lines 1331–1380, 1572–1598): `dim3B38Matrix`..`dim3B311Matrix`,
    `exists_traceGroup_dim3I2O1_of_isBlockTraceMatrix`, `dim3_case_I2O1_classification`.
  - Subcase `(I₂, E₁)` (lines 1384–1432, 1601–1628): `dim3B312Matrix`..`dim3B315Matrix`,
    `exists_traceGroup_dim3I2E1_of_isBlockTraceMatrix`, `dim3_case_I2E1_classification`.
- On line 1346 of `arXiv:2303.00862v1`, the invertibility condition for the `G(I₂, O₁)` matrix
  `M(x₁, x₂)` is printed as `2 x₁ ≠ x₂` instead of `2 x₁ ≠ 1` and `x₂ ≠ 0`. Its determinant is
  `(2 x₁ - 1) x₂` (`det_dim3I2GroupMatrix`), refuted by `(1/2, 2)` and `(1, 2)`
  (`dim3I2O1_literal_L1346_false`).
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. `2 + 1` block indexing for `[I₂, t₁]` and the symmetry matrix `M(x₁, x₂)` -/

/-- Canonical equivalence `Fin 3 ≃ BlockIdx [.I 2, t₁]` when `t₁.dim = 1`. -/
def blockIdxEquivFinThreeI2 {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) :
    Fin 3 ≃ BlockIdx [.I 2, t₁] where
  toFun
    | ⟨0, _⟩ => ⟨0, ⟨0, by simp⟩⟩
    | ⟨1, _⟩ => ⟨0, ⟨1, by simp⟩⟩
    | ⟨2, _⟩ => ⟨1, ⟨0, by simp [h₁]⟩⟩
  invFun
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 0
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 1
    | ⟨⟨1, _⟩, _⟩ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨k, j⟩ ↦ by
    fin_cases k
    · fin_cases j <;> rfl
    · have hj := j.isLt; simp [h₁] at hj
      exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by dsimp; omega))

@[simp, grind =] theorem blockIdxEquivFinThreeI2_zero {t₁ : CanonicalRankOneType}
    (h₁ : t₁.dim = 1) : blockIdxEquivFinThreeI2 h₁ 0 = ⟨0, ⟨0, by simp⟩⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinThreeI2_one {t₁ : CanonicalRankOneType}
    (h₁ : t₁.dim = 1) : blockIdxEquivFinThreeI2 h₁ 1 = ⟨0, ⟨1, by simp⟩⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinThreeI2_two {t₁ : CanonicalRankOneType}
    (h₁ : t₁.dim = 1) : blockIdxEquivFinThreeI2 h₁ 2 = ⟨1, ⟨0, by simp [h₁]⟩⟩ := (rfl)

private theorem ext_blockIdx_i2 {F : Type*} {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    {M N : Matrix (BlockIdx [.I 2, t₁]) (BlockIdx [.I 2, t₁]) F}
    (h : ∀ i j : Fin 3, M (blockIdxEquivFinThreeI2 h₁ i) (blockIdxEquivFinThreeI2 h₁ j) =
      N (blockIdxEquivFinThreeI2 h₁ i) (blockIdxEquivFinThreeI2 h₁ j)) : M = N := by
  ext p q
  rw [← (blockIdxEquivFinThreeI2 h₁).apply_symm_apply p,
    ← (blockIdxEquivFinThreeI2 h₁).apply_symm_apply q]
  exact h _ _

private theorem two_ne_zero_of_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 :=
  fun h ↦ hchar (neg_one_eq_one_iff.mp (by linear_combination -h))

private theorem iRoot_ne_zero {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    iRoot ≠ 0 := fun h ↦ by
  rw [h, zero_pow (by decide)] at hi; exact one_ne_zero (neg_eq_zero.mp hi.symm)

private theorem submatrix_mul_submatrix {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [NonUnitalNonAssocSemiring R] (e : ι₁ ≃ ι₂) (M N : Matrix ι₁ ι₁ R) :
    M.submatrix e.symm e.symm * N.submatrix e.symm e.symm = (M * N).submatrix e.symm e.symm := by
  ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private theorem hadamardSq_submatrix {ι₁ ι₂ R : Type*} [Semiring R] (e : ι₁ ≃ ι₂)
    (M : Matrix ι₁ ι₁ R) :
    hadamardSq (M.submatrix e.symm e.symm) = (hadamardSq M).submatrix e.symm e.symm := by
  ext p q; simp [hadamardSq_apply]

/-- The `3 × 3` block-diagonal symmetry matrix `M(x₁, x₂)` for `G(I₂, O₁)` (and `G(I₂, E₁)` at
`x₂ = 1`). -/
def dim3I2GroupMatrix (R : Type*) [CommRing R] (iRoot x₁ x₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then x₁ else if j = 1 then iRoot - iRoot * x₁ else 0)
    else if i = 1 then (if j = 0 then iRoot * x₁ - iRoot else if j = 1 then x₁ else 0)
    else if j = 2 then x₂ else 0
theorem dim3I2GroupMatrix_def (R : Type*) [CommRing R] (iRoot x₁ x₂ : R) :
    dim3I2GroupMatrix R iRoot x₁ x₂ = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then x₁ else if j = 1 then iRoot - iRoot * x₁ else 0)
      else if i = 1 then (if j = 0 then iRoot * x₁ - iRoot else if j = 1 then x₁ else 0)
      else if j = 2 then x₂ else 0 := (rfl)
@[simp, grind =] theorem dim3I2GroupMatrix_apply {R : Type*} [CommRing R] (iRoot x₁ x₂ : R)
    (i j : Fin 3) : dim3I2GroupMatrix R iRoot x₁ x₂ i j =
      if i = 0 then (if j = 0 then x₁ else if j = 1 then iRoot - iRoot * x₁ else 0)
      else if i = 1 then (if j = 0 then iRoot * x₁ - iRoot else if j = 1 then x₁ else 0)
      else if j = 2 then x₂ else 0 := (rfl)

/-- Determinant of `dim3I2GroupMatrix`: `det M(x₁, x₂) = (2 * x₁ - 1) * x₂` when `iRoot² = -1`. -/
theorem det_dim3I2GroupMatrix {R : Type*} [CommRing R] {iRoot : R} (hi : iRoot ^ 2 = -1)
    (x₁ x₂ : R) : (dim3I2GroupMatrix R iRoot x₁ x₂).det = (2 * x₁ - 1) * x₂ := by
  rw [Matrix.det_fin_three]; simp only [dim3I2GroupMatrix_apply]; norm_num
  linear_combination x₂ * (1 - x₁) ^ 2 * hi

/-- Invertibility of `dim3I2GroupMatrix` over a field: `IsUnit M(x₁, x₂) ↔ 2 * x₁ ≠ 1 ∧ x₂ ≠ 0`. -/
theorem isUnit_dim3I2GroupMatrix_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (x₁ x₂ : F) : IsUnit (dim3I2GroupMatrix F iRoot x₁ x₂) ↔ 2 * x₁ ≠ 1 ∧ x₂ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_dim3I2GroupMatrix hi, isUnit_iff_ne_zero, mul_ne_zero_iff,
    sub_ne_zero]

/-- Explicit counterexample over any field with `ringChar F ≠ 2` and `iRoot² = -1` showing that
`2 * x₁ ≠ x₂` neither implies nor is implied by `IsUnit (dim3I2GroupMatrix F iRoot x₁ x₂)`. -/
theorem dim3I2O1_literal_L1346_counterexample_of_ne_two {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1) :
    (2 * (2⁻¹ : F) ≠ (2 : F) ∧ ¬ IsUnit (dim3I2GroupMatrix F iRoot (2⁻¹ : F) 2)) ∧
      (2 * (1 : F) = (2 : F) ∧ IsUnit (dim3I2GroupMatrix F iRoot 1 2)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ne_two hchar
  have hmul : (2 : F) * (2⁻¹ : F) = 1 := mul_inv_cancel₀ h2
  refine ⟨⟨fun h ↦ one_ne_zero (by linear_combination hmul - h), ?_⟩, ⟨mul_one 2, ?_⟩⟩
  · rw [isUnit_dim3I2GroupMatrix_iff hi]; exact fun ⟨h1, _⟩ ↦ h1 hmul
  · rw [isUnit_dim3I2GroupMatrix_iff hi]
    exact ⟨fun h ↦ one_ne_zero (by linear_combination h), h2⟩

/-- Concrete disproof over `AlgebraicClosure ℚ` of the literal invertibility condition
`2 * x₁ ≠ x₂` for `G(I₂, O₁)`. -/
theorem dim3I2O1_literal_L1346_false :
    let F := AlgebraicClosure ℚ
    IsAlgClosed F ∧ CharZero F ∧ ∃ iRoot : F, iRoot ^ 2 = -1 ∧
      (2 * (2⁻¹ : F) ≠ (2 : F) ∧ ¬ IsUnit (dim3I2GroupMatrix F iRoot (2⁻¹ : F) 2)) ∧
      (2 * (1 : F) = (2 : F) ∧ IsUnit (dim3I2GroupMatrix F iRoot 1 2)) := by
  obtain ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := AlgebraicClosure ℚ)
  exact ⟨inferInstance, inferInstance, iRoot, hi,
    dim3I2O1_literal_L1346_counterexample_of_ne_two (by rw [ringChar.eq_zero]; decide) hi⟩

/-! ### 2. Private block-trace characterization and explicit `G(I₂, O₁)` / `G(I₂, E₁)` action -/

private def i2BlockMat {R : Type*} [One R] (iRoot a13 a23 a31 d : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 2 then a13 else 1)
    else if i = 1 then (if j = 2 then a23 else iRoot)
    else if j = 2 then d else a31

private theorem finrank_span_pair_map_i2 {F A B : Type*} [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (φ : A ≃ₙₐ[F] B) (x y : A) :
    Module.finrank F (Submodule.span F {φ x, φ y}) =
      Module.finrank F (Submodule.span F {x, y}) := by
  let e := NonAssocAlgebra.toLinearEquiv φ
  rw [← show (Submodule.span F {x, y}).map e.toLinearMap = Submodule.span F {φ x, φ y} by
    rw [Submodule.map_span, Set.image_pair]; rfl,
    (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]

private theorem finrank_span_i2BlockMat_iff {F : Type*} [Field F] (iRoot a13 a23 a31 d : F) :
    let M := i2BlockMat iRoot a13 a23 a31 d
    Module.finrank F (Submodule.span F
      {colStdBasis M 0 * colStdBasis M 0, colStdBasis M 2 * colStdBasis M 2}) = 2 ↔
      a23 ≠ a13 * iRoot ∨ d ≠ a13 * a31 := by
  let M := i2BlockMat iRoot a13 a23 a31 d
  let v₀ := colStdBasis M 0 * colStdBasis M 0; let v₂ := colStdBasis M 2 * colStdBasis M 2
  have hv₀ (k : Fin 3) : v₀ k = M k 0 := colStdBasis_mul_self_apply M 0 k
  have hv₂ (k : Fin 3) : v₂ k = M k 2 := colStdBasis_mul_self_apply M 2 k
  refine ⟨fun hdim ↦ ?_, fun hne ↦ ?_⟩
  · by_contra! h
    have hv₂_eq : v₂ = a13 • v₀ := funext fun k ↦ by
      rw [hv₂, colOfMatrix_smul_apply, hv₀]; fin_cases k <;> simp [M, i2BlockMat, h.1, h.2]
    have hle : Submodule.span F {v₀, v₂} ≤ Submodule.span F {v₀} :=
      Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨Submodule.mem_span_singleton_self _,
        Submodule.mem_span_singleton.mpr ⟨a13, hv₂_eq.symm⟩⟩)
    have hv0_le : Module.finrank F (Submodule.span F {v₀}) ≤ 1 :=
      (eq_or_ne v₀ 0).elim
        (fun h0 ↦ by rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1)
        fun h0 ↦ (finrank_span_singleton h0).le
    have h1 := (Submodule.finrank_mono hle).trans hv0_le
    change Module.finrank F (Submodule.span F {v₀, v₂}) = 2 at hdim; omega
  · have hli : LinearIndependent F ![v₀, v₂] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hrow (k : Fin 3) : g 0 * M k 0 + g 1 * M k 2 = 0 := by
        have hc := congrFun hg k
        rw [Fin.sum_univ_two, colOfMatrix_add_apply, colOfMatrix_smul_apply,
          colOfMatrix_smul_apply, colOfMatrix_zero_apply] at hc
        simpa [hv₀, hv₂] using hc
      have h0 : g 0 * 1 + g 1 * a13 = 0 := by simpa [M, i2BlockMat] using hrow 0
      have h1 : g 0 * iRoot + g 1 * a23 = 0 := by simpa [M, i2BlockMat] using hrow 1
      have h2 : g 0 * a31 + g 1 * d = 0 := by simpa [M, i2BlockMat] using hrow 2
      have hg1 : g 1 = 0 := hne.elim
        (fun hne1 ↦ (mul_eq_zero.mp (show g 1 * (a23 - a13 * iRoot) = 0 by
          linear_combination h1 - iRoot * h0)).resolve_right (sub_ne_zero.mpr hne1))
        (fun hne2 ↦ (mul_eq_zero.mp (show g 1 * (d - a13 * a31) = 0 by
          linear_combination h2 - a31 * h0)).resolve_right (sub_ne_zero.mpr hne2))
      fin_cases i
      · change g 0 = 0; linear_combination h0 - a13 * hg1
      · exact hg1
    rw [← show Set.range ![v₀, v₂] = {v₀, v₂} by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm],
      finrank_span_eq_card hli, Fintype.card_fin]

private theorem isBlockTraceMatrix_i2BlockMat_iff {F : Type*} [Field F] {iRoot : F}
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) (a13 a23 a31 d : F)
    (hd : d = t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩) :
    IsBlockTraceMatrix F iRoot [.I 2, t₁]
      ((i2BlockMat iRoot a13 a23 a31 d).submatrix (blockIdxEquivFinThreeI2 h₁).symm
        (blockIdxEquivFinThreeI2 h₁).symm) ↔ a23 ≠ a13 * iRoot ∨ d ≠ a13 * a31 := by
  let e := blockIdxEquivFinThreeI2 h₁; let M := i2BlockMat iRoot a13 a23 a31 d
  let φ := colOfMatrixSubmatrixEquiv e.symm M
  have hcol01 : colStdBasis M 1 * colStdBasis M 1 = colStdBasis M 0 * colStdBasis M 0 :=
    funext fun k ↦ by
      rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply]
      fin_cases k <;> simp [M, i2BlockMat]
  have hne01 : (0 : Fin ([.I 2, t₁] : List CanonicalRankOneType).length) ≠ 1 :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  refine ⟨fun hM ↦ ?_, fun hne ↦ ?_⟩
  · have hsp := (isBlockTraceMatrix_iff.mp hM).2.2.2 0 1 hne01 ⟨0, by simp⟩ ⟨0, by simp [h₁]⟩
    rw [← finrank_span_pair_map_i2 φ, map_mul φ, map_mul φ, colOfMatrixSubmatrixEquiv_basis,
      colOfMatrixSubmatrixEquiv_basis] at hsp
    exact (finrank_span_i2BlockMat_iff iRoot a13 a23 a31 d).mp hsp
  · refine isBlockTraceMatrix_iff.mpr ⟨fun k i j ↦ ?_, hasRepeatedBlockCols_iff.mpr
      fun p k j₁ j₂ ↦ ?_, (NonAssocAlgebra.isNonDegenerate_congr φ).mpr
      ((isNonDegenerate_colOfMatrix_iff M).mpr fun j ↦ ?_), fun k₁ k₂ hk j₁ j₂ ↦ ?_⟩
    · fin_cases k
      · fin_cases i <;> fin_cases j <;>
          first
          | (change M 0 0 = iAlgMatrix F 2 iRoot 0 0; simp [M, i2BlockMat, iAlgMatrix_apply])
          | (change M 0 1 = iAlgMatrix F 2 iRoot 0 1; simp [M, i2BlockMat, iAlgMatrix_apply])
          | (change M 1 0 = iAlgMatrix F 2 iRoot 1 0; simp [M, i2BlockMat, iAlgMatrix_apply])
          | (change M 1 1 = iAlgMatrix F 2 iRoot 1 1; simp [M, i2BlockMat, iAlgMatrix_apply])
      · have hi0 : i = ⟨0, by simp [h₁]⟩ := Fin.ext (by have := i.isLt; simp [h₁] at this; omega)
        have hj0 : j = ⟨0, by simp [h₁]⟩ := Fin.ext (by have := j.isLt; simp [h₁] at this; omega)
        subst hi0 hj0
        change M (e.symm (e 2)) (e.symm (e 2)) = _; rw [e.symm_apply_apply]
        simpa [M, i2BlockMat] using hd
    · fin_cases k
      · fin_cases j₁ <;> fin_cases j₂
        · rfl
        · change M (e.symm p) 0 = M (e.symm p) 1
          generalize e.symm p = r; fin_cases r <;> simp [M, i2BlockMat]
        · change M (e.symm p) 1 = M (e.symm p) 0
          generalize e.symm p = r; fin_cases r <;> simp [M, i2BlockMat]
        · rfl
      · have hj : j₁ = j₂ := Fin.ext (by
          have h1 := j₁.isLt; have h2 := j₂.isLt; simp [h₁] at h1 h2; omega)
        subst hj; rfl
    · fin_cases j
      · exact ⟨0, by simp [M, i2BlockMat]⟩
      · exact ⟨0, by simp [M, i2BlockMat]⟩
      · by_contra! hall
        have h0 : a13 = 0 := by simpa [M, i2BlockMat] using hall 0
        have h1 : a23 = 0 := by simpa [M, i2BlockMat] using hall 1
        have h2 : d = 0 := by simpa [M, i2BlockMat] using hall 2
        rcases hne with hne1 | hne2
        · exact hne1 (by simp [h0, h1])
        · exact hne2 (by simp [h0, h2])
    · rw [← finrank_span_pair_map_i2 φ, map_mul φ, map_mul φ, colOfMatrixSubmatrixEquiv_basis,
        colOfMatrixSubmatrixEquiv_basis]
      have h2 := (finrank_span_i2BlockMat_iff iRoot a13 a23 a31 d).mpr hne
      have hpair (j : Fin 2) : Module.finrank F (Submodule.span F
          {colStdBasis M (e.symm ⟨0, j⟩) * colStdBasis M (e.symm ⟨0, j⟩),
            colStdBasis M 2 * colStdBasis M 2}) = 2 := by
        fin_cases j
        · exact h2
        · change Module.finrank F (Submodule.span F
            {colStdBasis M 1 * colStdBasis M 1, colStdBasis M 2 * colStdBasis M 2}) = 2
          rw [hcol01]; exact h2
      fin_cases k₁ <;> fin_cases k₂
      · exact (hk rfl).elim
      · have hj2 : j₂ = ⟨0, by simp [h₁]⟩ :=
          Fin.ext (by have := j₂.isLt; simp [h₁] at this; omega)
        subst hj2; exact hpair j₁
      · have hj1 : j₁ = ⟨0, by simp [h₁]⟩ :=
          Fin.ext (by have := j₁.isLt; simp [h₁] at this; omega)
        subst hj1; rw [Set.pair_comm]; exact hpair j₂
      · exact (hk rfl).elim

private theorem eq_i2BlockMat_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    {M : Matrix (BlockIdx [.I 2, t₁]) (BlockIdx [.I 2, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [.I 2, t₁] M) :
    let e := blockIdxEquivFinThreeI2 h₁
    let a13 := M (e 0) (e 2); let a23 := M (e 1) (e 2); let a31 := M (e 2) (e 0)
    let d := t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩
    M = (i2BlockMat iRoot a13 a23 a31 d).submatrix e.symm e.symm ∧
      (a23 ≠ a13 * iRoot ∨ d ≠ a13 * a31) := by
  let e := blockIdxEquivFinThreeI2 h₁
  let a13 := M (e 0) (e 2); let a23 := M (e 1) (e 2); let a31 := M (e 2) (e 0)
  let d := t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩
  have hMeq : M = (i2BlockMat iRoot a13 a23 a31 d).submatrix e.symm e.symm := by
    refine ext_blockIdx_i2 h₁ fun i j ↦ ?_
    rw [Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    have hdiag := (isBlockTraceMatrix_iff.mp hM).1
    have hrep := hasRepeatedBlockCols_iff.mp (isBlockTraceMatrix_iff.mp hM).2.1
    have hI (a b : Fin 2) : M ⟨0, a⟩ ⟨0, b⟩ = iAlgMatrix F 2 iRoot a b := hdiag 0 a b
    fin_cases i <;> fin_cases j
    · exact (hI 0 0).trans (by simp [i2BlockMat, iAlgMatrix_apply])
    · exact (hI 0 1).trans (by simp [i2BlockMat, iAlgMatrix_apply])
    · rfl
    · exact (hI 1 0).trans (by simp [i2BlockMat, iAlgMatrix_apply])
    · exact (hI 1 1).trans (by simp [i2BlockMat, iAlgMatrix_apply])
    · rfl
    · rfl
    · simpa [e, i2BlockMat, a31] using hrep (e 2) 0 ⟨1, by simp⟩ ⟨0, by simp⟩
    · exact hdiag 1 ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩
  exact ⟨hMeq, (isBlockTraceMatrix_i2BlockMat_iff h₁ a13 a23 a31 d rfl).mp (hMeq ▸ hM)⟩

private noncomputable def i2GroupInvMat {F : Type*} [Field F] (iRoot x₁ x₂ : F) :
    Matrix (Fin 3) (Fin 3) F :=
  let lam := 2 * x₁ - 1
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then x₁ / lam else if j = 1 then (iRoot * x₁ - iRoot) / lam else 0)
    else if i = 1 then (if j = 0 then (iRoot - iRoot * x₁) / lam else if j = 1 then x₁ / lam else 0)
    else if j = 2 then x₂⁻¹ else 0

private theorem submatrix_one_eq {ι₁ ι₂ R : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    [Zero R] [One R] (e : ι₁ ≃ ι₂) :
    (1 : Matrix ι₁ ι₁ R).submatrix e.symm e.symm = 1 := by
  ext p q; rcases eq_or_ne p q with rfl | h <;> [simp; simp [h]]

private noncomputable def i2BlockGL {F : Type*} [Field F] {t₁ : CanonicalRankOneType}
    (h₁ : t₁.dim = 1) {iRoot x₁ x₂ : F} (hi : iRoot ^ 2 = -1) (h2x : 2 * x₁ ≠ 1) (hx₂ : x₂ ≠ 0) :
    GL (BlockIdx [.I 2, t₁]) F where
  val := (dim3I2GroupMatrix F iRoot x₁ x₂).submatrix (blockIdxEquivFinThreeI2 h₁).symm
    (blockIdxEquivFinThreeI2 h₁).symm
  inv := (i2GroupInvMat iRoot x₁ x₂).submatrix (blockIdxEquivFinThreeI2 h₁).symm
    (blockIdxEquivFinThreeI2 h₁).symm
  val_inv := by
    have hlam : 2 * x₁ - 1 ≠ 0 := sub_ne_zero.mpr h2x
    rw [submatrix_mul_submatrix, ← submatrix_one_eq (blockIdxEquivFinThreeI2 h₁)]
    congr 1; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dim3I2GroupMatrix_apply, i2GroupInvMat,
        Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero,
        zero_add, mul_inv_cancel₀ hx₂]
    · rw [show x₁ * (x₁ / (2 * x₁ - 1)) + (iRoot - iRoot * x₁) * ((iRoot - iRoot * x₁) /
          (2 * x₁ - 1)) = (x₁ * x₁ + (iRoot - iRoot * x₁) * (iRoot - iRoot * x₁)) / (2 * x₁ - 1)
          by ring, div_eq_iff hlam]; linear_combination (1 - x₁) ^ 2 * hi
    · ring
    · ring
    · rw [show (iRoot * x₁ - iRoot) * ((iRoot * x₁ - iRoot) / (2 * x₁ - 1)) + x₁ * (x₁ /
          (2 * x₁ - 1)) = ((iRoot * x₁ - iRoot) * (iRoot * x₁ - iRoot) + x₁ * x₁) / (2 * x₁ - 1)
          by ring, div_eq_iff hlam]; linear_combination (x₁ - 1) ^ 2 * hi
  inv_val := by
    have hlam : 2 * x₁ - 1 ≠ 0 := sub_ne_zero.mpr h2x
    rw [submatrix_mul_submatrix, ← submatrix_one_eq (blockIdxEquivFinThreeI2 h₁)]
    congr 1; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dim3I2GroupMatrix_apply, i2GroupInvMat,
        Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero,
        zero_add, inv_mul_cancel₀ hx₂]
    · rw [show x₁ / (2 * x₁ - 1) * x₁ + (iRoot * x₁ - iRoot) / (2 * x₁ - 1) * (iRoot * x₁ - iRoot)
          = (x₁ * x₁ + (iRoot * x₁ - iRoot) * (iRoot * x₁ - iRoot)) / (2 * x₁ - 1) by ring,
        div_eq_iff hlam]; linear_combination (x₁ - 1) ^ 2 * hi
    · ring
    · ring
    · rw [show (iRoot - iRoot * x₁) / (2 * x₁ - 1) * (iRoot - iRoot * x₁) + x₁ / (2 * x₁ - 1) * x₁
          = ((iRoot - iRoot * x₁) * (iRoot - iRoot * x₁) + x₁ * x₁) / (2 * x₁ - 1) by ring,
        div_eq_iff hlam]; linear_combination (1 - x₁) ^ 2 * hi

private theorem blockDiagonal'_eq_dim3I2GroupMatrix {F : Type*} [Field F]
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) (iRoot x₁ x₂ : F)
    (D : ∀ k : Fin ([CanonicalRankOneType.I 2, t₁]).length,
      Matrix (Fin (([CanonicalRankOneType.I 2, t₁]).get k).dim)
        (Fin (([CanonicalRankOneType.I 2, t₁]).get k).dim) F)
    (hD0 : D 0 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then x₁ else if i = 0 ∧ j = 1 then iRoot - iRoot * x₁
      else if i = 1 ∧ j = 0 then iRoot * x₁ - iRoot else x₁)
    (hD1 : D 1 = Matrix.of fun _ _ ↦ x₂) :
    Matrix.blockDiagonal' D = (dim3I2GroupMatrix F iRoot x₁ x₂).submatrix
      (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm := by
  have h01 : (0 : Fin ([CanonicalRankOneType.I 2, t₁]).length) ≠ 1 :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  refine ext_blockIdx_i2 h₁ fun i j ↦ ?_
  change Matrix.blockDiagonal' D _ _ = dim3I2GroupMatrix F iRoot x₁ x₂
    ((blockIdxEquivFinThreeI2 h₁).symm _) ((blockIdxEquivFinThreeI2 h₁).symm _)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, blockIdxEquivFinThreeI2_zero,
      blockIdxEquivFinThreeI2_one, blockIdxEquivFinThreeI2_two, dim3I2GroupMatrix_apply,
      ↓reduceIte, Fin.reduceEq] <;>
    first
    | (rw [Matrix.blockDiagonal'_apply_eq, hD0]; rfl)
    | (rw [Matrix.blockDiagonal'_apply_eq, hD1]; rfl)
    | rw [Matrix.blockDiagonal'_apply_ne _ _ _ h01]
    | rw [Matrix.blockDiagonal'_apply_ne _ _ _ h01.symm]

private theorem i2BlockGL_mem_traceGroup {F : Type*} [Field F] {t₁ : CanonicalRankOneType}
    (h₁ : t₁.dim = 1) {iRoot x₁ x₂ : F} (hi : iRoot ^ 2 = -1) (h2x : 2 * x₁ ≠ 1) (hx₂ : x₂ ≠ 0)
    (hAut₁ : IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x₂)) :
    i2BlockGL h₁ hi h2x hx₂ ∈ traceGroup F iRoot [.I 2, t₁] := by
  let D : ∀ k : Fin ([CanonicalRankOneType.I 2, t₁]).length,
      Matrix (Fin (([CanonicalRankOneType.I 2, t₁]).get k).dim)
        (Fin (([CanonicalRankOneType.I 2, t₁]).get k).dim) F
    | ⟨0, _⟩ => Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then x₁ else if i = 0 ∧ j = 1 then iRoot - iRoot * x₁
        else if i = 1 ∧ j = 0 then iRoot * x₁ - iRoot else x₁
    | ⟨1, _⟩ => Matrix.of fun _ _ ↦ x₂
  refine blockDiagSubgroup_le_traceGroup F iRoot [.I 2, t₁] (mem_blockDiagSubgroup_iff.mpr
    ⟨D, (blockDiagonal'_eq_dim3I2GroupMatrix h₁ iRoot x₁ x₂ D rfl rfl).symm, fun k ↦ ?_⟩)
  fin_cases k
  · exact (isBlockAutMatrix_I_iff hi (by decide)).mpr ((isIAlgAutMatrix_two_iff hi _).mpr
      ⟨x₁, h2x, rfl⟩)
  · exact hAut₁

private theorem isBlockAutMatrix_O1_i2 {F : Type*} [Field F] (iRoot : F) {x : F} (hx : x ≠ 0) :
    IsBlockAutMatrix F iRoot (.O 1) (Matrix.of fun _ _ ↦ x) := by
  refine (isBlockAutMatrix_O_iff iRoot (n := 1)).mpr ⟨x ^ 2, pow_ne_zero 2 hx, ?_⟩
  ext (i : Fin 1) (j : Fin 1); rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change ((Matrix.of fun _ _ ↦ x).transpose * (Matrix.of fun _ _ ↦ x) : Matrix (Fin 1) _ F) 0 0 =
    (x ^ 2 • (1 : Matrix (Fin 1) (Fin 1) F)) 0 0; simp [Matrix.mul_apply, sq]

private theorem isBlockAutMatrix_E1_i2 {F : Type*} [Field F] (iRoot : F) :
    IsBlockAutMatrix F iRoot (.E 1) (Matrix.of fun _ _ ↦ (1 : F)) := by
  refine (isBlockAutMatrix_E_iff iRoot (n := 1)).mpr (isEAlgAutMatrix_iff.mpr
    ⟨fun i _ ↦ ⟨rfl, fun j hj ↦ (hj (Subsingleton.elim j i)).elim,
      fun k hk ↦ (hk (Subsingleton.elim k i)).elim⟩, ?_⟩)
  ext (i : Fin 1) (j : Fin 1); rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change ((Matrix.of fun _ _ ↦ (1 : F)).transpose * (Matrix.of fun _ _ ↦ (1 : F)) :
    Matrix (Fin 1) _ F) 0 0 = (1 : Matrix (Fin 1) (Fin 1) F) 0 0; simp [Matrix.mul_apply]

private theorem eq_i2BlockGL_of_mem_traceGroup {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    {g : GL (BlockIdx [.I 2, t₁]) F} (hg : g ∈ traceGroup F iRoot [.I 2, t₁]) :
    ∃ (x₁ x₂ : F) (h2x : 2 * x₁ ≠ 1) (hx₂ : x₂ ≠ 0), g = i2BlockGL h₁ hi h2x hx₂ ∧
      IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x₂) := by
  rcases mem_traceGroup_iff.mp hg with ⟨d, hd, p, hp, rfl⟩
  rcases mem_blockPermSubgroup_iff.mp hp with ⟨σ, hσ, hpM⟩
  have h2_cases : ∀ k : Fin ([CanonicalRankOneType.I 2, t₁]).length, k = 0 ∨ k = 1 :=
    fun k ↦ by fin_cases k <;> simp
  have hσ_id : σ = 1 := by
    ext k; fin_cases k
    · rcases h2_cases (σ 0) with h0 | h0
      · simpa using congrArg Fin.val h0
      · have hbad := hσ 0; rw [h0] at hbad
        have hd' : t₁.dim = 2 := by simpa using congrArg CanonicalRankOneType.dim hbad
        omega
    · rcases h2_cases (σ 1) with h1 | h1
      · have hbad := hσ 1; rw [h1] at hbad
        have hd' : (2 : ℕ) = t₁.dim := by simpa using congrArg CanonicalRankOneType.dim hbad
        omega
      · simpa using congrArg Fin.val h1
  have hpe : blockPermEquiv σ hσ = 1 := by
    subst hσ_id; exact Equiv.ext fun ⟨_, _⟩ ↦ Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl)
  rw [show p = 1 from Units.ext (by rw [hpM, hpe, Matrix.permMatrix_one, Units.val_one]), mul_one]
  rcases mem_blockDiagSubgroup_iff.mp hd with ⟨D, hdM, hAut⟩
  obtain ⟨x₁, h2x, hD0⟩ := (isIAlgAutMatrix_two_iff hi (D 0)).mp
    ((isBlockAutMatrix_I_iff hi (by decide)).mp (hAut 0))
  let x₂ : F := D 1 ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩
  have hD1 : D 1 = Matrix.of fun _ _ ↦ x₂ := by
    ext a b
    have ha : a = ⟨0, by simp [h₁]⟩ := Fin.ext (by have := a.isLt; simp [h₁] at this; omega)
    have hb : b = ⟨0, by simp [h₁]⟩ := Fin.ext (by have := b.isLt; simp [h₁] at this; omega)
    subst ha hb; rfl
  have hx₂ : x₂ ≠ 0 := by
    rcases (isBlockAutMatrix_iff.mp (hAut 1)).2 with ⟨lam, hlam, hC⟩
    have h00 := congrArg (fun N ↦ N ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩) hC
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨0, by simp [h₁]⟩] at h00
    · simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00
      exact fun h0 ↦ hlam (by rw [← h00]; exact mul_eq_zero.mpr (Or.inl h0))
    · intro r hr; exact absurd (Fin.ext (by have := r.isLt; simp [h₁] at this; omega)) hr
  exact ⟨x₁, x₂, h2x, hx₂,
    Units.ext (hdM.trans (blockDiagonal'_eq_dim3I2GroupMatrix h₁ iRoot x₁ x₂ D hD0 hD1)),
    hD1 ▸ hAut 1⟩

private theorem traceAction_i2BlockGL_i2BlockMat {F : Type*} [Field F] {t₁ : CanonicalRankOneType}
    (h₁ : t₁.dim = 1) {iRoot x₁ x₂ : F} (hi : iRoot ^ 2 = -1) (h2x : 2 * x₁ ≠ 1) (hx₂ : x₂ ≠ 0)
    (a13 a23 a31 d : F) :
    let e := blockIdxEquivFinThreeI2 h₁
    let a13' := (iRoot * a23 * (x₁ - 1) + a13 * x₁) * x₂ ^ 2 / (2 * x₁ - 1)
    let a23' := (iRoot * a13 * (1 - x₁) + a23 * x₁) * x₂ ^ 2 / (2 * x₁ - 1)
    let a31' := a31 * (2 * x₁ - 1) / x₂
    traceAction (i2BlockGL h₁ hi h2x hx₂)
      ((i2BlockMat iRoot a13 a23 a31 d).submatrix e.symm e.symm) =
      (i2BlockMat iRoot a13' a23' a31' (d * x₂)).submatrix e.symm e.symm := by
  intro e a13' a23' a31'
  have hlam : 2 * x₁ - 1 ≠ 0 := sub_ne_zero.mpr h2x
  have hval : (i2BlockGL h₁ hi h2x hx₂ : Matrix _ _ F) =
      (dim3I2GroupMatrix F iRoot x₁ x₂).submatrix e.symm e.symm := rfl
  have hinv : (((i2BlockGL h₁ hi h2x hx₂)⁻¹ : GL _ F) : Matrix _ _ F) =
      (i2GroupInvMat iRoot x₁ x₂).submatrix e.symm e.symm := rfl
  rw [traceAction_eq_gl_inv, hval, hinv, hadamardSq_submatrix, submatrix_mul_submatrix,
    submatrix_mul_submatrix, Matrix.mul_assoc]
  congr 1
  let M1 : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 2 then a13 * x₂ ^ 2 else 2 * x₁ - 1)
    else if i = 1 then (if j = 2 then a23 * x₂ ^ 2 else iRoot * (2 * x₁ - 1))
    else if j = 2 then d * x₂ ^ 2 else a31 * (2 * x₁ - 1)
  have hM1 : i2BlockMat iRoot a13 a23 a31 d *
      hadamardSq (dim3I2GroupMatrix F iRoot x₁ x₂) = M1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, i2BlockMat, hadamardSq_apply,
        dim3I2GroupMatrix_apply, M1, Matrix.of_apply, ↓reduceIte, Fin.reduceEq, one_ne_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] <;>
      first
      | linear_combination (x₁ - 1) ^ 2 * hi
      | linear_combination iRoot * (x₁ - 1) ^ 2 * hi
      | linear_combination a31 * (x₁ - 1) ^ 2 * hi
  have hcancel (a b : F) : a / (2 * x₁ - 1) * (b * (2 * x₁ - 1)) = a * b := by
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hlam]
  rw [hM1]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, i2GroupInvMat, M1, i2BlockMat,
      Matrix.of_apply, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, zero_add, a13', a23', a31']
  · rw [div_mul_cancel₀ _ hlam, hcancel]; linear_combination (x₁ - 1) * hi
  · rw [div_mul_cancel₀ _ hlam, hcancel]; linear_combination (x₁ - 1) * hi
  · ring
  · rw [div_mul_cancel₀ _ hlam, hcancel]; ring
  · rw [div_mul_cancel₀ _ hlam, hcancel]; ring
  · ring
  · ring
  · ring
  · field_simp [hx₂]

private theorem i2_action_eigen_identities {F : Type*} [Field F] {iRoot x₁ x₂ : F}
    (hi : iRoot ^ 2 = -1) (h2x : 2 * x₁ ≠ 1) (a13 a23 : F) :
    let a13' := (iRoot * a23 * (x₁ - 1) + a13 * x₁) * x₂ ^ 2 / (2 * x₁ - 1)
    let a23' := (iRoot * a13 * (1 - x₁) + a23 * x₁) * x₂ ^ 2 / (2 * x₁ - 1)
    a13' + iRoot * a23' = x₂ ^ 2 * (a13 + iRoot * a23) ∧
      a13' - iRoot * a23' = x₂ ^ 2 / (2 * x₁ - 1) * (a13 - iRoot * a23) := by
  intro a13' a23'
  have hlam : 2 * x₁ - 1 ≠ 0 := sub_ne_zero.mpr h2x
  refine ⟨?_, ?_⟩
  · rw [show a13' + iRoot * a23' = ((iRoot * a23 * (x₁ - 1) + a13 * x₁) * x₂ ^ 2 +
        iRoot * ((iRoot * a13 * (1 - x₁) + a23 * x₁) * x₂ ^ 2)) / (2 * x₁ - 1) by
          dsimp [a13', a23']; ring,
      div_eq_iff hlam]; linear_combination a13 * (1 - x₁) * x₂ ^ 2 * hi
  · rw [show a13' - iRoot * a23' = ((iRoot * a23 * (x₁ - 1) + a13 * x₁) * x₂ ^ 2 -
        iRoot * ((iRoot * a13 * (1 - x₁) + a23 * x₁) * x₂ ^ 2)) / (2 * x₁ - 1) by
          dsimp [a13', a23']; ring,
      show x₂ ^ 2 / (2 * x₁ - 1) * (a13 - iRoot * a23) =
        x₂ ^ 2 * (a13 - iRoot * a23) / (2 * x₁ - 1) by ring]
    congr 1; linear_combination -a13 * (1 - x₁) * x₂ ^ 2 * hi

private theorem eq_one_of_isBlockAutMatrix_E1_i2 {F : Type*} [Field F] {iRoot x : F}
    (h : IsBlockAutMatrix F iRoot (.E 1) (Matrix.of fun _ _ ↦ x)) : x = 1 :=
  (isEAlgAutMatrix_iff.mp ((isBlockAutMatrix_E_iff iRoot (n := 1)).mp h)).1 0 rfl |>.1

private theorem i2_action_invariants_of_eq {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    {a13 a23 a31 d a13' a23' a31' d' : F} {g : GL (BlockIdx [.I 2, t₁]) F}
    (hg : g ∈ traceGroup F iRoot [.I 2, t₁])
    (hact : traceAction g ((i2BlockMat iRoot a13 a23 a31 d).submatrix
        (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm) =
      (i2BlockMat iRoot a13' a23' a31' d').submatrix
        (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm) :
    ∃ (x₁ x₂ : F), 2 * x₁ ≠ 1 ∧ x₂ ≠ 0 ∧
      IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x₂) ∧
      a13' = (iRoot * a23 * (x₁ - 1) + a13 * x₁) * x₂ ^ 2 / (2 * x₁ - 1) ∧
      a23' = (iRoot * a13 * (1 - x₁) + a23 * x₁) * x₂ ^ 2 / (2 * x₁ - 1) ∧
      a31' = a31 * (2 * x₁ - 1) / x₂ ∧
      a13' + iRoot * a23' = x₂ ^ 2 * (a13 + iRoot * a23) ∧
      a13' - iRoot * a23' = x₂ ^ 2 / (2 * x₁ - 1) * (a13 - iRoot * a23) := by
  obtain ⟨x₁, x₂, h2x, hx₂, rfl, hAut₁⟩ := eq_i2BlockGL_of_mem_traceGroup hi h₁ hg
  rw [traceAction_i2BlockGL_i2BlockMat h₁ hi h2x hx₂] at hact
  let e := blockIdxEquivFinThreeI2 h₁
  have h02 := congrArg (fun N ↦ N (e 0) (e 2)) hact
  have h12 := congrArg (fun N ↦ N (e 1) (e 2)) hact
  have h20 := congrArg (fun N ↦ N (e 2) (e 0)) hact
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    at h02 h12 h20
  simp only [i2BlockMat, Matrix.of_apply, ↓reduceIte, Fin.reduceEq] at h02 h12 h20
  obtain ⟨hu, hv⟩ := i2_action_eigen_identities hi h2x (x₂ := x₂) a13 a23
  exact ⟨x₁, x₂, h2x, hx₂, hAut₁, h02.symm, h12.symm, h20.symm, h02 ▸ h12 ▸ hu, h02 ▸ h12 ▸ hv⟩

/-! ### 3. Canonical models `B_{3,8}` through `B_{3,15}` and their invariants -/

/-- Structure matrix `[[1, 1, α], [iRoot, iRoot, 0], [1, 1, 0]]` of `B_{3,8}^α`. -/
def dim3B38Matrix (R : Type*) [Zero R] [One R] (iRoot α : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
    else if i = 1 then (if j = 2 then 0 else iRoot) else if j = 2 then 0 else 1
theorem dim3B38Matrix_def (R : Type*) [Zero R] [One R] (iRoot α : R) :
    dim3B38Matrix R iRoot α = Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then 0 else iRoot) else if j = 2 then 0 else 1 := (rfl)
@[simp, grind =] theorem dim3B38Matrix_apply {R : Type*} [Zero R] [One R] (iRoot α : R)
    (i j : Fin 3) : dim3B38Matrix R iRoot α i j = if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then 0 else iRoot) else if j = 2 then 0 else 1 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,8}^α`. -/
abbrev dim3B38Alg (R : Type*) [Zero R] [One R] (iRoot α : R) : Type _ :=
  colOfMatrix (dim3B38Matrix R iRoot α)

/-- Structure matrix `[[1, 1, 1], [iRoot, iRoot, ±iRoot], [1, 1, 0]]` of `B_{3,9}^±`. -/
def dim3B39Matrix (R : Type*) [Zero R] [One R] [Neg R] (iRoot : R) (pos : Bool) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then 1
    else if i = 1 then (if j = 2 then (if pos then iRoot else -iRoot) else iRoot)
    else if j = 2 then 0 else 1
theorem dim3B39Matrix_def (R : Type*) [Zero R] [One R] [Neg R] (iRoot : R) (pos : Bool) :
    dim3B39Matrix R iRoot pos = Matrix.of fun i j : Fin 3 ↦ if i = 0 then 1
      else if i = 1 then (if j = 2 then (if pos then iRoot else -iRoot) else iRoot)
      else if j = 2 then 0 else 1 := (rfl)
@[simp, grind =] theorem dim3B39Matrix_apply {R : Type*} [Zero R] [One R] [Neg R] (iRoot : R)
    (pos : Bool) (i j : Fin 3) : dim3B39Matrix R iRoot pos i j = if i = 0 then 1
      else if i = 1 then (if j = 2 then (if pos then iRoot else -iRoot) else iRoot)
      else if j = 2 then 0 else 1 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,9}^±`. -/
abbrev dim3B39Alg (R : Type*) [Zero R] [One R] [Neg R] (iRoot : R) (pos : Bool) : Type _ :=
  colOfMatrix (dim3B39Matrix R iRoot pos)

/-- Structure matrix `[[1, 1, 1], [iRoot, iRoot, 0], [0, 0, 0]]` of `B_{3,10}`. -/
def dim3B310Matrix (R : Type*) [Zero R] [One R] (iRoot : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then 1 else if i = 1 then (if j = 2 then 0 else iRoot) else 0
theorem dim3B310Matrix_def (R : Type*) [Zero R] [One R] (iRoot : R) :
    dim3B310Matrix R iRoot = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then 1 else if i = 1 then (if j = 2 then 0 else iRoot) else 0 := (rfl)
@[simp, grind =] theorem dim3B310Matrix_apply {R : Type*} [Zero R] [One R] (iRoot : R)
    (i j : Fin 3) : dim3B310Matrix R iRoot i j =
      if i = 0 then 1 else if i = 1 then (if j = 2 then 0 else iRoot) else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,10}`. -/
abbrev dim3B310Alg (R : Type*) [Zero R] [One R] (iRoot : R) : Type _ :=
  colOfMatrix (dim3B310Matrix R iRoot)

/-- Structure matrix `[[1, 1, 1], [iRoot, iRoot, -iRoot], [0, 0, 0]]` of `B_{3,11}`. -/
def dim3B311Matrix (R : Type*) [Zero R] [One R] [Neg R] (iRoot : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then 1 else if i = 1 then (if j = 2 then -iRoot else iRoot) else 0
theorem dim3B311Matrix_def (R : Type*) [Zero R] [One R] [Neg R] (iRoot : R) :
    dim3B311Matrix R iRoot = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then 1 else if i = 1 then (if j = 2 then -iRoot else iRoot) else 0 := (rfl)
@[simp, grind =] theorem dim3B311Matrix_apply {R : Type*} [Zero R] [One R] [Neg R] (iRoot : R)
    (i j : Fin 3) : dim3B311Matrix R iRoot i j =
      if i = 0 then 1 else if i = 1 then (if j = 2 then -iRoot else iRoot) else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,11}`. -/
abbrev dim3B311Alg (R : Type*) [Zero R] [One R] [Neg R] (iRoot : R) : Type _ :=
  colOfMatrix (dim3B311Matrix R iRoot)

/-- Structure matrix `[[1, 1, α], [iRoot, iRoot, β], [1, 1, 1]]` of `B_{3,12}^{α, β}`. -/
def dim3B312Matrix (R : Type*) [One R] (iRoot α β : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 2 then α else 1) else if i = 1 then (if j = 2 then β else iRoot) else 1
theorem dim3B312Matrix_def (R : Type*) [One R] (iRoot α β : R) :
    dim3B312Matrix R iRoot α β = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then β else iRoot) else 1 := (rfl)
@[simp, grind =] theorem dim3B312Matrix_apply {R : Type*} [One R] (iRoot α β : R) (i j : Fin 3) :
    dim3B312Matrix R iRoot α β i j = if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then β else iRoot) else 1 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,12}^{α, β}`. -/
abbrev dim3B312Alg (R : Type*) [One R] (iRoot α β : R) : Type _ :=
  colOfMatrix (dim3B312Matrix R iRoot α β)

/-- Structure matrix `[[1, 1, α], [iRoot, iRoot, 0], [0, 0, 1]]` of `B_{3,13}^α`. -/
def dim3B313Matrix (R : Type*) [Zero R] [One R] (iRoot α : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
    else if i = 1 then (if j = 2 then 0 else iRoot) else if j = 2 then 1 else 0
theorem dim3B313Matrix_def (R : Type*) [Zero R] [One R] (iRoot α : R) :
    dim3B313Matrix R iRoot α = Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then 0 else iRoot) else if j = 2 then 1 else 0 := (rfl)
@[simp, grind =] theorem dim3B313Matrix_apply {R : Type*} [Zero R] [One R] (iRoot α : R)
    (i j : Fin 3) : dim3B313Matrix R iRoot α i j = if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then 0 else iRoot) else if j = 2 then 1 else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,13}^α`. -/
abbrev dim3B313Alg (R : Type*) [Zero R] [One R] (iRoot α : R) : Type _ :=
  colOfMatrix (dim3B313Matrix R iRoot α)

/-- Structure matrix `[[1, 1, 1], [iRoot, iRoot, iRoot], [0, 0, 1]]` of `B_{3,14}`. -/
def dim3B314Matrix (R : Type*) [Zero R] [One R] (iRoot : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then 1 else if i = 1 then iRoot else if j = 2 then 1 else 0
theorem dim3B314Matrix_def (R : Type*) [Zero R] [One R] (iRoot : R) :
    dim3B314Matrix R iRoot = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then 1 else if i = 1 then iRoot else if j = 2 then 1 else 0 := (rfl)
@[simp, grind =] theorem dim3B314Matrix_apply {R : Type*} [Zero R] [One R] (iRoot : R)
    (i j : Fin 3) : dim3B314Matrix R iRoot i j =
      if i = 0 then 1 else if i = 1 then iRoot else if j = 2 then 1 else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,14}`. -/
abbrev dim3B314Alg (R : Type*) [Zero R] [One R] (iRoot : R) : Type _ :=
  colOfMatrix (dim3B314Matrix R iRoot)

/-- Structure matrix `[[1, 1, α], [iRoot, iRoot, -α * iRoot], [0, 0, 1]]` of `B_{3,15}^α`. -/
def dim3B315Matrix (R : Type*) [Zero R] [One R] [Neg R] [Mul R] (iRoot α : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
    else if i = 1 then (if j = 2 then -α * iRoot else iRoot) else if j = 2 then 1 else 0
theorem dim3B315Matrix_def (R : Type*) [Zero R] [One R] [Neg R] [Mul R] (iRoot α : R) :
    dim3B315Matrix R iRoot α = Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then -α * iRoot else iRoot)
      else if j = 2 then 1 else 0 := (rfl)
@[simp, grind =] theorem dim3B315Matrix_apply {R : Type*} [Zero R] [One R] [Neg R] [Mul R]
    (iRoot α : R) (i j : Fin 3) : dim3B315Matrix R iRoot α i j =
      if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then -α * iRoot else iRoot)
      else if j = 2 then 1 else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,15}^α`. -/
abbrev dim3B315Alg (R : Type*) [Zero R] [One R] [Neg R] [Mul R] (iRoot α : R) : Type _ :=
  colOfMatrix (dim3B315Matrix R iRoot α)

/-- At `α = 0`, `dim3B313Matrix` coincides with `dim3B315Matrix`, explaining why `B_{3,13}^α`
restricts to `α ≠ 0` while `B_{3,15}^α` ranges over all `α`. -/
theorem dim3B313Matrix_zero_eq_dim3B315Matrix_zero {R : Type*} [Ring R] (iRoot : R) :
    dim3B313Matrix R iRoot 0 = dim3B315Matrix R iRoot 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem dim3B38_eq_tpl {R : Type*} [Zero R] [One R] (iRoot α : R) :
    dim3B38Matrix R iRoot α = i2BlockMat iRoot α 0 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]
private theorem dim3B39_eq_tpl {R : Type*} [Zero R] [One R] [Neg R] (iRoot : R) (pos : Bool) :
    dim3B39Matrix R iRoot pos = i2BlockMat iRoot 1 (if pos then iRoot else -iRoot) 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]
private theorem dim3B310_eq_tpl {R : Type*} [Zero R] [One R] (iRoot : R) :
    dim3B310Matrix R iRoot = i2BlockMat iRoot 1 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]
private theorem dim3B311_eq_tpl {R : Type*} [Zero R] [One R] [Neg R] (iRoot : R) :
    dim3B311Matrix R iRoot = i2BlockMat iRoot 1 (-iRoot) 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]
private theorem dim3B312_eq_tpl {R : Type*} [One R] (iRoot α β : R) :
    dim3B312Matrix R iRoot α β = i2BlockMat iRoot α β 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]
private theorem dim3B313_eq_tpl {R : Type*} [Zero R] [One R] (iRoot α : R) :
    dim3B313Matrix R iRoot α = i2BlockMat iRoot α 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]
private theorem dim3B314_eq_tpl {R : Type*} [Zero R] [One R] (iRoot : R) :
    dim3B314Matrix R iRoot = i2BlockMat iRoot 1 iRoot 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]
private theorem dim3B315_eq_tpl {R : Type*} [Zero R] [One R] [Neg R] [Mul R] (iRoot α : R) :
    dim3B315Matrix R iRoot α = i2BlockMat iRoot α (-α * iRoot) 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i2BlockMat]

private theorem deltaTrace_of_isBlockTraceMatrix_i2 {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    (hsort : ([CanonicalRankOneType.I 2, t₁]).Pairwise rankOneTypeGE) (hv₁ : t₁.IsValid)
    {M : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F iRoot [.I 2, t₁]
      (M.submatrix (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm)) :
    deltaTrace F (colOfMatrix M) = [.I 2, t₁] := by
  have hval : ∀ t ∈ ([CanonicalRankOneType.I 2, t₁]), t.IsValid := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> [simp; exact hv₁]
  rw [← deltaTrace_congr (colOfMatrixSubmatrixEquiv (blockIdxEquivFinThreeI2 h₁).symm M)]
  exact deltaTrace_colOfMatrix_of_isBlockTraceMatrix hi hsort hval hM

private theorem deltaIndex_of_deltaTrace_i2 {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    {t₁ : CanonicalRankOneType} (h : deltaTrace F A = [.I 2, t₁]) (h₁ : t₁.dim = 1) :
    deltaIndex F A = [2, 1] := by
  rw [← deltaTrace_map_dim, h]; simp [h₁]

/-- `B_{3,8}^α` is a block-canonical `(I₂, O₁)` matrix iff `α ≠ 0`. -/
theorem isBlockTraceMatrix_dim3B38_iff {F : Type*} [Field F] {iRoot : F} (α : F) :
    IsBlockTraceMatrix F iRoot [.I 2, .O 1]
      ((dim3B38Matrix F iRoot α).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) ↔ α ≠ 0 := by
  rw [dim3B38_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl α 0 1 0 (by simp)]
  exact ⟨fun h h0 ↦ by rcases h with h | h <;> simp [h0] at h,
    fun hα ↦ Or.inr (by simpa using hα.symm)⟩
/-- The `Δ`-trace of `B_{3,8}^α` (`iRoot² = -1`) is `[I₂, O₁]` iff `α ≠ 0`. -/
theorem deltaTrace_dim3B38Alg_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (α : F) : deltaTrace F (dim3B38Alg F iRoot α) = [.I 2, .O 1] ↔ α ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun hα ↦ deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp)
    ((isBlockTraceMatrix_dim3B38_iff α).mpr hα)⟩
  subst h0
  have hnd : ¬ NonAssocAlgebra.IsNonDegenerate F (dim3B38Alg F iRoot 0) := by
    rw [isNonDegenerate_colOfMatrix_iff]; push Not; exact ⟨2, fun i ↦ by fin_cases i <;> simp⟩
  have htr : deltaTrace F (dim3B38Alg F iRoot 0) = [] := by
    rw [deltaTrace_def, dite_eq_right_of_eq_false (eq_false fun h' ↦ hnd h'.2)]
  rw [htr] at h; exact nomatch h
/-- The `Δ`-trace of `B_{3,8}^α` (`α ≠ 0`, `iRoot² = -1`) is `[I₂, O₁]`. -/
theorem deltaTrace_dim3B38Alg {F : Type*} [Field F] {iRoot α : F} (hi : iRoot ^ 2 = -1)
    (hα : α ≠ 0) : deltaTrace F (dim3B38Alg F iRoot α) = [.I 2, .O 1] :=
  (deltaTrace_dim3B38Alg_iff hi α).mpr hα
/-- The `δ`-index of `B_{3,8}^α` (`α ≠ 0`, `iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B38Alg {F : Type*} [Field F] {iRoot α : F} (hi : iRoot ^ 2 = -1)
    (hα : α ≠ 0) : deltaIndex F (dim3B38Alg F iRoot α) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B38Alg hi hα) rfl

/-- `B_{3,9}^±` is a block-canonical `(I₂, O₁)` matrix over every field. -/
theorem isBlockTraceMatrix_dim3B39 {F : Type*} [Field F] (iRoot : F) (pos : Bool) :
    IsBlockTraceMatrix F iRoot [.I 2, .O 1]
      ((dim3B39Matrix F iRoot pos).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) := by
  rw [dim3B39_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl _ _ _ _ (by simp)]
  exact Or.inr (by simp)
/-- The `Δ`-trace of `B_{3,9}^±` (`iRoot² = -1`) is `[I₂, O₁]`. -/
theorem deltaTrace_dim3B39Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (pos : Bool) : deltaTrace F (dim3B39Alg F iRoot pos) = [.I 2, .O 1] :=
  deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp)
    (isBlockTraceMatrix_dim3B39 iRoot pos)
/-- The `δ`-index of `B_{3,9}^±` (`iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B39Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (pos : Bool) : deltaIndex F (dim3B39Alg F iRoot pos) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B39Alg hi pos) rfl

/-- `B_{3,10}` is a block-canonical `(I₂, O₁)` matrix whenever `iRoot² = -1`. -/
theorem isBlockTraceMatrix_dim3B310 {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    IsBlockTraceMatrix F iRoot [.I 2, .O 1]
      ((dim3B310Matrix F iRoot).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) := by
  rw [dim3B310_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl _ _ _ _ (by simp)]
  exact Or.inl (by simpa using (iRoot_ne_zero hi).symm)
/-- The `Δ`-trace of `B_{3,10}` (`iRoot² = -1`) is `[I₂, O₁]`. -/
theorem deltaTrace_dim3B310Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaTrace F (dim3B310Alg F iRoot) = [.I 2, .O 1] :=
  deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp) (isBlockTraceMatrix_dim3B310 hi)
/-- The `δ`-index of `B_{3,10}` (`iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B310Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaIndex F (dim3B310Alg F iRoot) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B310Alg hi) rfl

/-- `B_{3,11}` is a block-canonical `(I₂, O₁)` matrix when `ringChar F ≠ 2` and `iRoot² = -1`. -/
theorem isBlockTraceMatrix_dim3B311 {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) :
    IsBlockTraceMatrix F iRoot [.I 2, .O 1]
      ((dim3B311Matrix F iRoot).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) := by
  rw [dim3B311_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl _ _ _ _ (by simp)]
  exact Or.inl fun h ↦ mul_ne_zero (two_ne_zero_of_ne_two hchar) (iRoot_ne_zero hi)
    (by linear_combination -h)
/-- The `Δ`-trace of `B_{3,11}` (`ringChar F ≠ 2`, `iRoot² = -1`) is `[I₂, O₁]`. -/
theorem deltaTrace_dim3B311Alg {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) : deltaTrace F (dim3B311Alg F iRoot) = [.I 2, .O 1] :=
  deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp)
    (isBlockTraceMatrix_dim3B311 hchar hi)
/-- The `δ`-index of `B_{3,11}` (`ringChar F ≠ 2`, `iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B311Alg {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) : deltaIndex F (dim3B311Alg F iRoot) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B311Alg hchar hi) rfl

/-- `B_{3,12}^{α, β}` is a block-canonical `(I₂, E₁)` matrix iff `α ≠ 1 ∨ β ≠ iRoot`. -/
theorem isBlockTraceMatrix_dim3B312_iff {F : Type*} [Field F] (iRoot α β : F) :
    IsBlockTraceMatrix F iRoot [.I 2, .E 1]
      ((dim3B312Matrix F iRoot α β).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) ↔ α ≠ 1 ∨ β ≠ iRoot := by
  rw [dim3B312_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl α β 1 1 (by simp)]
  by_cases hα : α = 1
  · subst hα; simp
  · simp [hα, Ne.symm hα]
/-- The `Δ`-trace of `B_{3,12}^{α, β}` (`iRoot² = -1`) is `[I₂, E₁]` iff `α ≠ 1 ∨ β ≠ iRoot`. -/
theorem deltaTrace_dim3B312Alg_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (α β : F) : deltaTrace F (dim3B312Alg F iRoot α β) = [.I 2, .E 1] ↔ α ≠ 1 ∨ β ≠ iRoot := by
  refine ⟨fun h ↦ ?_, fun hab ↦ deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp)
    ((isBlockTraceMatrix_dim3B312_iff iRoot α β).mpr hab)⟩
  by_contra! h1; rcases h1 with ⟨hα1, hβi⟩; rw [hα1, hβi] at h
  let M := dim3B312Matrix F iRoot 1 iRoot
  let v : colOfMatrix M := colStdBasis M 0 * colStdBasis M 0
  have hv_nz : v ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [v, M] at this
  have hall (j : Fin 3) : colStdBasis M j * colStdBasis M j = v := funext fun k ↦ by
    rw [colStdBasis_mul_self_apply, show v k = M k 0 from colStdBasis_mul_self_apply M 0 k]
    fin_cases j <;> fin_cases k <;> simp [M]
  have hsq1 : Module.finrank F (NonAssocAlgebra.squareSubmodule F (colOfMatrix M)) = 1 := by
    rw [show NonAssocAlgebra.squareSubmodule F (colOfMatrix M) = Submodule.span F {v} from
      le_antisymm (by rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
                      intro x _ y _; rw [(isNaturalBasis_colStdBasis _).mul_eq_sum_repr]
                      exact Submodule.sum_mem _ fun j _ ↦ by
                        rw [hall j]; exact Submodule.smul_mem _ _ (by simp))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (NonAssocAlgebra.mul_mem_squareSubmodule (R := F) _ _))),
      finrank_span_singleton hv_nz]
  have hnd : NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) :=
    (isNonDegenerate_colOfMatrix_iff M).mpr fun j ↦ ⟨0, by fin_cases j <;> simp [M]⟩
  have hidx := deltaIndex_eq_singleton_of_finrank_squareSubmodule_eq_one
    (isEvolutionAlgebra_colOfMatrix M) hnd hsq1
  rw [← deltaTrace_map_dim] at hidx
  have hMtr : deltaTrace F (colOfMatrix M) = [.I 2, .E 1] := h
  rw [hMtr] at hidx; simp at hidx
/-- The `Δ`-trace of `B_{3,12}^{α, β}` (`α ≠ 1 ∨ β ≠ iRoot`, `iRoot² = -1`) is `[I₂, E₁]`. -/
theorem deltaTrace_dim3B312Alg {F : Type*} [Field F] {iRoot α β : F} (hi : iRoot ^ 2 = -1)
    (h : α ≠ 1 ∨ β ≠ iRoot) : deltaTrace F (dim3B312Alg F iRoot α β) = [.I 2, .E 1] :=
  (deltaTrace_dim3B312Alg_iff hi α β).mpr h
/-- The `δ`-index of `B_{3,12}^{α, β}` (`α ≠ 1 ∨ β ≠ iRoot`, `iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B312Alg {F : Type*} [Field F] {iRoot α β : F} (hi : iRoot ^ 2 = -1)
    (h : α ≠ 1 ∨ β ≠ iRoot) : deltaIndex F (dim3B312Alg F iRoot α β) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B312Alg hi h) rfl

/-- `B_{3,13}^α` is a block-canonical `(I₂, E₁)` matrix for every `α : F`. -/
theorem isBlockTraceMatrix_dim3B313 {F : Type*} [Field F] (iRoot α : F) :
    IsBlockTraceMatrix F iRoot [.I 2, .E 1]
      ((dim3B313Matrix F iRoot α).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) := by
  rw [dim3B313_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl _ _ _ _ (by simp)]
  exact Or.inr (by simp)
/-- The `Δ`-trace of `B_{3,13}^α` (`iRoot² = -1`) is `[I₂, E₁]`. -/
theorem deltaTrace_dim3B313Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) (α : F) :
    deltaTrace F (dim3B313Alg F iRoot α) = [.I 2, .E 1] :=
  deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp)
    (isBlockTraceMatrix_dim3B313 iRoot α)
/-- The `δ`-index of `B_{3,13}^α` (`iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B313Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) (α : F) :
    deltaIndex F (dim3B313Alg F iRoot α) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B313Alg hi α) rfl

/-- `B_{3,14}` is a block-canonical `(I₂, E₁)` matrix over every field. -/
theorem isBlockTraceMatrix_dim3B314 {F : Type*} [Field F] (iRoot : F) :
    IsBlockTraceMatrix F iRoot [.I 2, .E 1]
      ((dim3B314Matrix F iRoot).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) := by
  rw [dim3B314_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl _ _ _ _ (by simp)]
  exact Or.inr (by simp)
/-- The `Δ`-trace of `B_{3,14}` (`iRoot² = -1`) is `[I₂, E₁]`. -/
theorem deltaTrace_dim3B314Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaTrace F (dim3B314Alg F iRoot) = [.I 2, .E 1] :=
  deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp)
    (isBlockTraceMatrix_dim3B314 iRoot)
/-- The `δ`-index of `B_{3,14}` (`iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B314Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaIndex F (dim3B314Alg F iRoot) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B314Alg hi) rfl

/-- `B_{3,15}^α` is a block-canonical `(I₂, E₁)` matrix for every `α : F`. -/
theorem isBlockTraceMatrix_dim3B315 {F : Type*} [Field F] (iRoot α : F) :
    IsBlockTraceMatrix F iRoot [.I 2, .E 1]
      ((dim3B315Matrix F iRoot α).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) := by
  rw [dim3B315_eq_tpl, isBlockTraceMatrix_i2BlockMat_iff rfl _ _ _ _ (by simp)]
  exact Or.inr (by simp)
/-- The `Δ`-trace of `B_{3,15}^α` (`iRoot² = -1`) is `[I₂, E₁]`. -/
theorem deltaTrace_dim3B315Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) (α : F) :
    deltaTrace F (dim3B315Alg F iRoot α) = [.I 2, .E 1] :=
  deltaTrace_of_isBlockTraceMatrix_i2 hi rfl (by decide) (by simp)
    (isBlockTraceMatrix_dim3B315 iRoot α)
/-- The `δ`-index of `B_{3,15}^α` (`iRoot² = -1`) is `[2, 1]`. -/
theorem deltaIndex_dim3B315Alg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) (α : F) :
    deltaIndex F (dim3B315Alg F iRoot α) = [2, 1] :=
  deltaIndex_of_deltaTrace_i2 (deltaTrace_dim3B315Alg hi α) rfl

/-! ### 4. Orbit reductions for `E(I₂, O₁)` and `E(I₂, E₁)` -/

private theorem solve_x1_of_lam {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {lam : F}
    (hlam : lam ≠ 0) : ∃ x₁ : F, 2 * x₁ ≠ 1 ∧ 2 * x₁ - 1 = lam := by
  have h2 := two_ne_zero_of_ne_two hchar
  exact ⟨(lam + 1) / 2, fun h ↦ hlam (by field_simp [h2] at h; linear_combination h),
    by field_simp [h2]; ring⟩

private theorem traceAction_i2BlockGL_eq_of_uv {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) {iRoot x₁ x₂ a13 a23 a31 d b13 b23 b31 d' : F}
    (hi : iRoot ^ 2 = -1) (h2x : 2 * x₁ ≠ 1) (hx₂ : x₂ ≠ 0)
    (hu : x₂ ^ 2 * (a13 + iRoot * a23) = b13 + iRoot * b23)
    (hv : x₂ ^ 2 / (2 * x₁ - 1) * (a13 - iRoot * a23) = b13 - iRoot * b23)
    (h31 : a31 * (2 * x₁ - 1) / x₂ = b31) (hd : d * x₂ = d') :
    let e := blockIdxEquivFinThreeI2 h₁
    traceAction (i2BlockGL h₁ hi h2x hx₂)
      ((i2BlockMat iRoot a13 a23 a31 d).submatrix e.symm e.symm) =
      (i2BlockMat iRoot b13 b23 b31 d').submatrix e.symm e.symm := by
  intro e
  rw [traceAction_i2BlockGL_i2BlockMat h₁ hi h2x hx₂]
  congr 1
  set a13' := (iRoot * a23 * (x₁ - 1) + a13 * x₁) * x₂ ^ 2 / (2 * x₁ - 1)
  set a23' := (iRoot * a13 * (1 - x₁) + a23 * x₁) * x₂ ^ 2 / (2 * x₁ - 1)
  obtain ⟨hu', hv'⟩ := i2_action_eigen_identities hi h2x (x₂ := x₂) a13 a23
  have h2 := two_ne_zero_of_ne_two hchar; have hi0 := iRoot_ne_zero hi
  have ha13 : a13' = b13 :=
    mul_left_cancel₀ h2 (by linear_combination (hu'.trans hu) + (hv'.trans hv))
  have ha23 : a23' = b23 :=
    mul_left_cancel₀ (mul_ne_zero h2 hi0) (by linear_combination (hu'.trans hu) - (hv'.trans hv))
  rw [ha13, ha23, h31, hd]

private noncomputable def algEquivOfTraceActionI2 {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) {iRoot : F}
    {M : Matrix (BlockIdx [.I 2, t₁]) (BlockIdx [.I 2, t₁]) F} {N : Matrix (Fin 3) (Fin 3) F}
    (φ₀ : A ≃ₙₐ[F] colOfMatrix M) (hrep : HasRepeatedBlockCols M)
    {g : GL (BlockIdx [.I 2, t₁]) F} (hg : g ∈ traceGroup F iRoot [.I 2, t₁])
    (hact : traceAction g M =
      N.submatrix (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm) :
    A ≃ₙₐ[F] colOfMatrix N :=
  φ₀.trans ((colOfMatrixEquivOfTraceAction hrep hg).symm.trans
    (hact ▸ colOfMatrixSubmatrixEquiv (blockIdxEquivFinThreeI2 h₁).symm N))

/-- Orbit reduction in `E(I₂, O₁)`: every block-canonical matrix in `E(I₂, O₁)` over an
algebraically closed field of characteristic `≠ 2` lies in the `G(I₂, O₁)`-orbit of `B_{3,8}^α`
(`α ≠ 0`), `B_{3,9}^±`, `B_{3,10}`, or `B_{3,11}`. -/
theorem exists_traceGroup_dim3I2O1_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    {M : Matrix (BlockIdx [.I 2, .O 1]) (BlockIdx [.I 2, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.I 2, .O 1] M) :
    let e := blockIdxEquivFinThreeI2 (t₁ := .O 1) rfl
    (∃ (α : F) (g : GL (BlockIdx [.I 2, .O 1]) F), α ≠ 0 ∧
      g ∈ traceGroup F iRoot [.I 2, .O 1] ∧
      traceAction g M = (dim3B38Matrix F iRoot α).submatrix e.symm e.symm) ∨
    (∃ (pos : Bool) (g : GL (BlockIdx [.I 2, .O 1]) F),
      g ∈ traceGroup F iRoot [.I 2, .O 1] ∧
      traceAction g M = (dim3B39Matrix F iRoot pos).submatrix e.symm e.symm) ∨
    (∃ g ∈ traceGroup F iRoot [.I 2, .O 1],
      traceAction g M = (dim3B310Matrix F iRoot).submatrix e.symm e.symm) ∨
    (∃ g ∈ traceGroup F iRoot [.I 2, .O 1],
      traceAction g M = (dim3B311Matrix F iRoot).submatrix e.symm e.symm) := by
  intro e; have h2 := two_ne_zero_of_ne_two hchar; have hi0 := iRoot_ne_zero hi
  obtain ⟨hMeq, hnc⟩ := eq_i2BlockMat_of_isBlockTraceMatrix (t₁ := .O 1) rfl hM
  set a13 := M (e 0) (e 2); set a23 := M (e 1) (e 2); set a31 := M (e 2) (e 0)
  have hd0 : (CanonicalRankOneType.O 1).toMatrix F iRoot ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
    simp
  rw [hd0] at hMeq hnc
  set u := a13 + iRoot * a23; set v := a13 - iRoot * a23
  have huv_ne : u = 0 → v = 0 → False := fun hu hv ↦ by
    have ha13 : a13 = 0 := mul_left_cancel₀ h2 (by linear_combination hu + hv)
    have ha23 : a23 = 0 := mul_left_cancel₀ (mul_ne_zero h2 hi0) (by linear_combination hu - hv)
    rcases hnc with h1 | h2' <;> simp [ha13, ha23] at *
  by_cases ha31 : a31 ≠ 0
  · by_cases hu : u ≠ 0
    · by_cases hv : v ≠ 0
      · obtain ⟨x₁, h2x, hlam⟩ := solve_x1_of_lam hchar (div_ne_zero hv hu)
        let x₂ : F := a31 * v / u; have hx₂ : x₂ ≠ 0 := div_ne_zero (mul_ne_zero ha31 hv) hu
        refine Or.inl ⟨x₂ ^ 2 * u, i2BlockGL rfl hi h2x hx₂, mul_ne_zero (pow_ne_zero 2 hx₂) hu,
          i2BlockGL_mem_traceGroup rfl hi h2x hx₂ (isBlockAutMatrix_O1_i2 iRoot hx₂), ?_⟩
        rw [hMeq, dim3B38_eq_tpl]
        refine traceAction_i2BlockGL_eq_of_uv hchar rfl hi h2x hx₂ (by ring) ?_ ?_ (by ring)
        · rw [hlam, show a13 - iRoot * a23 = v from rfl]; field_simp [hu, hv]; ring
        · rw [hlam]; dsimp [x₂]; field_simp [ha31, hu, hv]
      · push Not at hv
        obtain ⟨x₂, hx₂_sq⟩ := IsAlgClosed.isSquare (2 / u)
        have hx₂ : x₂ ≠ 0 := fun h0 ↦ div_ne_zero h2 hu (by rw [hx₂_sq, h0, mul_zero])
        obtain ⟨x₁, h2x, hlam⟩ := solve_x1_of_lam hchar (div_ne_zero hx₂ ha31)
        refine Or.inr (Or.inl ⟨false, i2BlockGL rfl hi h2x hx₂,
          i2BlockGL_mem_traceGroup rfl hi h2x hx₂ (isBlockAutMatrix_O1_i2 iRoot hx₂), ?_⟩)
        rw [hMeq, dim3B39_eq_tpl]
        refine traceAction_i2BlockGL_eq_of_uv hchar rfl hi h2x hx₂ ?_ ?_
          (by rw [hlam]; field_simp [ha31, hx₂]) (by ring)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show a13 + iRoot * a23 = u from rfl, sq, ← hx₂_sq, div_mul_cancel₀ _ hu]
          linear_combination hi
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show a13 - iRoot * a23 = v from rfl, hv, mul_zero]; linear_combination -hi
    · push Not at hu; have hv : v ≠ 0 := fun h0 ↦ huv_ne hu h0
      let x₂ : F := 2 / (a31 * v); have hx₂ : x₂ ≠ 0 := div_ne_zero h2 (mul_ne_zero ha31 hv)
      obtain ⟨x₁, h2x, hlam⟩ := solve_x1_of_lam hchar (div_ne_zero hx₂ ha31)
      refine Or.inr (Or.inl ⟨true, i2BlockGL rfl hi h2x hx₂,
        i2BlockGL_mem_traceGroup rfl hi h2x hx₂ (isBlockAutMatrix_O1_i2 iRoot hx₂), ?_⟩)
      rw [hMeq, dim3B39_eq_tpl]
      refine traceAction_i2BlockGL_eq_of_uv hchar rfl hi h2x hx₂ ?_ ?_
        (by rw [hlam]; field_simp [ha31, hx₂]) (by ring)
      · simp only [↓reduceIte]; rw [show a13 + iRoot * a23 = u from rfl, hu, mul_zero]
        linear_combination -hi
      · simp only [↓reduceIte]
        rw [hlam, show a13 - iRoot * a23 = v from rfl,
          show x₂ ^ 2 / (x₂ / a31) * v = 2 by dsimp [x₂]; field_simp [ha31, hv]]
        linear_combination hi
  · push Not at ha31
    by_cases hv : v ≠ 0
    · have hu : u ≠ 0 := fun hu0 ↦ hnc.elim
        (fun h1 ↦ h1 (mul_left_cancel₀ hi0 (by linear_combination hu0 - a13 * hi)))
        (fun h2' ↦ by simp [ha31] at h2')
      obtain ⟨x₂, hx₂_sq⟩ := IsAlgClosed.isSquare u⁻¹
      have hx₂ : x₂ ≠ 0 := fun h0 ↦ inv_ne_zero hu (by rw [hx₂_sq, h0, mul_zero])
      obtain ⟨x₁, h2x, hlam⟩ := solve_x1_of_lam hchar (div_ne_zero hv hu)
      refine Or.inr (Or.inr (Or.inl ⟨i2BlockGL rfl hi h2x hx₂,
        i2BlockGL_mem_traceGroup rfl hi h2x hx₂ (isBlockAutMatrix_O1_i2 iRoot hx₂), ?_⟩))
      rw [hMeq, dim3B310_eq_tpl]
      refine traceAction_i2BlockGL_eq_of_uv hchar rfl hi h2x hx₂ ?_ ?_ (by simp [ha31]) (by ring)
      · rw [show a13 + iRoot * a23 = u from rfl, sq, ← hx₂_sq, inv_mul_cancel₀ hu]; ring
      · rw [hlam, show a13 - iRoot * a23 = v from rfl, sq, ← hx₂_sq]; field_simp [hu, hv]; ring
    · push Not at hv; have hu : u ≠ 0 := fun h0 ↦ huv_ne h0 hv
      obtain ⟨x₂, hx₂_sq⟩ := IsAlgClosed.isSquare (2 / u)
      have hx₂ : x₂ ≠ 0 := fun h0 ↦ div_ne_zero h2 hu (by rw [hx₂_sq, h0, mul_zero])
      have h21 : 2 * (1 : F) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
      refine Or.inr (Or.inr (Or.inr ⟨i2BlockGL rfl hi h21 hx₂,
        i2BlockGL_mem_traceGroup rfl hi h21 hx₂ (isBlockAutMatrix_O1_i2 iRoot hx₂), ?_⟩))
      rw [hMeq, dim3B311_eq_tpl]
      refine traceAction_i2BlockGL_eq_of_uv hchar rfl hi h21 hx₂ ?_ ?_ (by simp [ha31]) (by ring)
      · rw [show a13 + iRoot * a23 = u from rfl, sq, ← hx₂_sq, div_mul_cancel₀ _ hu]
        linear_combination hi
      · rw [show a13 - iRoot * a23 = v from rfl, hv, mul_zero]; linear_combination -hi

/-- Abstract algebra classification for subcase `Δ(A) = (I₂, O₁)`. -/
theorem dim3_case_I2O1_classification {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hτ : deltaTrace F A = [.I 2, .O 1]) :
    (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B38Alg F iRoot α)) ∨
    (∃ pos : Bool, Nonempty (A ≃ₙₐ[F] dim3B39Alg F iRoot pos)) ∨
    Nonempty (A ≃ₙₐ[F] dim3B310Alg F iRoot) ∨
    Nonempty (A ≃ₙₐ[F] dim3B311Alg F iRoot) := by
  obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
  let φ₀ := equivColOfMatrix b hb; have hrep := (isBlockTraceMatrix_iff.mp hM).2.1
  rcases exists_traceGroup_dim3I2O1_of_isBlockTraceMatrix hchar hi hM with
    ⟨α, g, hα, hg, hact⟩ | ⟨pos, g, hg, hact⟩ | ⟨g, hg, hact⟩ | ⟨g, hg, hact⟩
  · exact Or.inl ⟨α, hα, ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩⟩
  · exact Or.inr (Or.inl ⟨pos, ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩))

/-- Orbit reduction in `E(I₂, E₁)`: every block-canonical matrix in `E(I₂, E₁)` over any field
with `ringChar F ≠ 2` and `iRoot² = -1` lies in the `G(I₂, E₁)`-orbit of `B_{3,12}^{α, β}`
(`α ≠ 1 ∨ β ≠ iRoot`), `B_{3,13}^α` (`α ≠ 0`), `B_{3,14}`, or `B_{3,15}^α`. -/
theorem exists_traceGroup_dim3I2E1_of_isBlockTraceMatrix {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    {M : Matrix (BlockIdx [.I 2, .E 1]) (BlockIdx [.I 2, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.I 2, .E 1] M) :
    let e := blockIdxEquivFinThreeI2 (t₁ := .E 1) rfl
    (∃ (α β : F) (g : GL (BlockIdx [.I 2, .E 1]) F), (α ≠ 1 ∨ β ≠ iRoot) ∧
      g ∈ traceGroup F iRoot [.I 2, .E 1] ∧
      traceAction g M = (dim3B312Matrix F iRoot α β).submatrix e.symm e.symm) ∨
    (∃ (α : F) (g : GL (BlockIdx [.I 2, .E 1]) F), α ≠ 0 ∧
      g ∈ traceGroup F iRoot [.I 2, .E 1] ∧
      traceAction g M = (dim3B313Matrix F iRoot α).submatrix e.symm e.symm) ∨
    (∃ g ∈ traceGroup F iRoot [.I 2, .E 1],
      traceAction g M = (dim3B314Matrix F iRoot).submatrix e.symm e.symm) ∨
    (∃ (α : F) (g : GL (BlockIdx [.I 2, .E 1]) F),
      g ∈ traceGroup F iRoot [.I 2, .E 1] ∧
      traceAction g M = (dim3B315Matrix F iRoot α).submatrix e.symm e.symm) := by
  intro e; have h2 := two_ne_zero_of_ne_two hchar; have hi0 := iRoot_ne_zero hi
  obtain ⟨hMeq, _⟩ := eq_i2BlockMat_of_isBlockTraceMatrix (t₁ := .E 1) rfl hM
  set a13 := M (e 0) (e 2); set a23 := M (e 1) (e 2); set a31 := M (e 2) (e 0)
  have hd1 : (CanonicalRankOneType.E 1).toMatrix F iRoot ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
    simp
  rw [hd1] at hMeq
  set u := a13 + iRoot * a23; set v := a13 - iRoot * a23
  by_cases ha31 : a31 ≠ 0
  · obtain ⟨x₁, h2x, hlam⟩ := solve_x1_of_lam hchar (inv_ne_zero ha31)
    let g := i2BlockGL (t₁ := .E 1) rfl hi h2x one_ne_zero
    have hg : g ∈ traceGroup F iRoot [.I 2, .E 1] :=
      i2BlockGL_mem_traceGroup rfl hi h2x one_ne_zero (isBlockAutMatrix_E1_i2 iRoot)
    let α := (iRoot * a23 * (x₁ - 1) + a13 * x₁) * (1 : F) ^ 2 / (2 * x₁ - 1)
    let β := (iRoot * a13 * (1 - x₁) + a23 * x₁) * (1 : F) ^ 2 / (2 * x₁ - 1)
    have hact : traceAction g M = (dim3B312Matrix F iRoot α β).submatrix e.symm e.symm := by
      rw [hMeq, traceAction_i2BlockGL_i2BlockMat rfl hi h2x one_ne_zero, dim3B312_eq_tpl]
      have h31 : a31 * (2 * x₁ - 1) / 1 = 1 := by rw [hlam, div_one, mul_inv_cancel₀ ha31]
      congr 1; rw [h31, mul_one]
    have hM' := traceAction_mem_isBlockTraceMatrix hM hg; rw [hact] at hM'
    exact Or.inl ⟨α, β, g, (isBlockTraceMatrix_dim3B312_iff iRoot α β).mp hM', hg, hact⟩
  · push Not at ha31
    by_cases hv : v ≠ 0
    · by_cases hu : u ≠ 0
      · obtain ⟨x₁, h2x, hlam⟩ := solve_x1_of_lam hchar (div_ne_zero hv hu)
        refine Or.inr (Or.inl ⟨u, i2BlockGL rfl hi h2x one_ne_zero, hu,
          i2BlockGL_mem_traceGroup rfl hi h2x one_ne_zero (isBlockAutMatrix_E1_i2 iRoot), ?_⟩)
        rw [hMeq, dim3B313_eq_tpl]
        refine traceAction_i2BlockGL_eq_of_uv hchar rfl hi h2x one_ne_zero (by ring) ?_
          (by simp [ha31]) (by ring)
        rw [hlam, show a13 - iRoot * a23 = v from rfl]; field_simp [hu, hv]; ring
      · push Not at hu
        obtain ⟨x₁, h2x, hlam⟩ := solve_x1_of_lam hchar (div_ne_zero hv h2)
        refine Or.inr (Or.inr (Or.inl ⟨i2BlockGL rfl hi h2x one_ne_zero,
          i2BlockGL_mem_traceGroup rfl hi h2x one_ne_zero (isBlockAutMatrix_E1_i2 iRoot), ?_⟩))
        rw [hMeq, dim3B314_eq_tpl]
        refine traceAction_i2BlockGL_eq_of_uv hchar rfl hi h2x one_ne_zero ?_ ?_
          (by simp [ha31]) (by ring)
        · rw [show a13 + iRoot * a23 = u from rfl, hu, mul_zero]; linear_combination -hi
        · rw [hlam, show a13 - iRoot * a23 = v from rfl,
            show (1 : F) ^ 2 / (v / 2) * v = 2 by field_simp [h2, hv]]
          linear_combination hi
    · push Not at hv
      have ha23 : a23 = -a13 * iRoot :=
        mul_left_cancel₀ hi0 (by linear_combination -hv + a13 * hi)
      refine Or.inr (Or.inr (Or.inr ⟨a13, 1, one_mem _, ?_⟩))
      rw [traceAction_one, hMeq, dim3B315_eq_tpl, ha23, ha31]

/-- Abstract algebra classification for subcase `Δ(A) = (I₂, E₁)`. -/
theorem dim3_case_I2E1_classification {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hτ : deltaTrace F A = [.I 2, .E 1]) :
    (∃ α β : F, (α ≠ 1 ∨ β ≠ iRoot) ∧ Nonempty (A ≃ₙₐ[F] dim3B312Alg F iRoot α β)) ∨
    (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B313Alg F iRoot α)) ∨
    Nonempty (A ≃ₙₐ[F] dim3B314Alg F iRoot) ∨
    (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B315Alg F iRoot α)) := by
  obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
  let φ₀ := equivColOfMatrix b hb; have hrep := (isBlockTraceMatrix_iff.mp hM).2.1
  rcases exists_traceGroup_dim3I2E1_of_isBlockTraceMatrix hchar hi hM with
    ⟨α, β, g, hab, hg, hact⟩ | ⟨α, g, hα, hg, hact⟩ | ⟨g, hg, hact⟩ | ⟨α, g, hg, hact⟩
  · exact Or.inl ⟨α, β, hab, ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩⟩
  · exact Or.inr (Or.inl ⟨α, hα, ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨α, ⟨algEquivOfTraceActionI2 rfl φ₀ hrep hg hact⟩⟩))

/-! ### 5. Exact isomorphism criteria and pairwise separation -/

private theorem exists_i2_invariants_of_algEquiv {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) (hv₁ : t₁.IsValid)
    {M M' : Matrix (Fin 3) (Fin 3) F} {a13 a23 a31 d a13' a23' a31' d' : F}
    (hMeq : M = i2BlockMat iRoot a13 a23 a31 d) (hMeq' : M' = i2BlockMat iRoot a13' a23' a31' d')
    (hM : IsBlockTraceMatrix F iRoot [.I 2, t₁]
      (M.submatrix (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm))
    (hM' : IsBlockTraceMatrix F iRoot [.I 2, t₁]
      (M'.submatrix (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm))
    (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M') :
    ∃ (x₁ x₂ : F), 2 * x₁ ≠ 1 ∧ x₂ ≠ 0 ∧
      IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x₂) ∧
      a13' = (iRoot * a23 * (x₁ - 1) + a13 * x₁) * x₂ ^ 2 / (2 * x₁ - 1) ∧
      a23' = (iRoot * a13 * (1 - x₁) + a23 * x₁) * x₂ ^ 2 / (2 * x₁ - 1) ∧
      a31' = a31 * (2 * x₁ - 1) / x₂ ∧
      a13' + iRoot * a23' = x₂ ^ 2 * (a13 + iRoot * a23) ∧
      a13' - iRoot * a23' = x₂ ^ 2 / (2 * x₁ - 1) * (a13 - iRoot * a23) := by
  let e := (blockIdxEquivFinThreeI2 h₁).symm
  have hval : ∀ t ∈ ([CanonicalRankOneType.I 2, t₁]), t.IsValid := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> [simp; exact hv₁]
  obtain ⟨g, hg, hact⟩ := (equiv_colOfMatrix_iff_exists_traceGroup hi hval hM hM').mp
    ⟨(colOfMatrixSubmatrixEquiv e M).trans (φ.trans (colOfMatrixSubmatrixEquiv e M').symm)⟩
  rw [hMeq, hMeq'] at hact
  exact i2_action_invariants_of_eq hi h₁ hg hact

private theorem isEmpty_algEquiv_i2_of_a31_one_zero {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) (hv₁ : t₁.IsValid)
    {M M' : Matrix (Fin 3) (Fin 3) F} {a13 a23 d a13' a23' d' : F}
    (hMeq : M = i2BlockMat iRoot a13 a23 1 d) (hMeq' : M' = i2BlockMat iRoot a13' a23' 0 d')
    (hM : IsBlockTraceMatrix F iRoot [.I 2, t₁]
      (M.submatrix (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm))
    (hM' : IsBlockTraceMatrix F iRoot [.I 2, t₁]
      (M'.submatrix (blockIdxEquivFinThreeI2 h₁).symm (blockIdxEquivFinThreeI2 h₁).symm)) :
    IsEmpty (colOfMatrix M ≃ₙₐ[F] colOfMatrix M') := ⟨fun φ ↦ by
  obtain ⟨_, x₂, h2x, hx₂, _, _, _, h31, _, _⟩ :=
    exists_i2_invariants_of_algEquiv hi h₁ hv₁ hMeq hMeq' hM hM' φ
  exact div_ne_zero (sub_ne_zero.mpr h2x) hx₂ (by simpa using h31.symm)⟩

/-- Rigidity of `B_{3,8}^α` (`α, α' ≠ 0`): `B_{3,8}^α ≅ B_{3,8}^{α'}` iff `α' = α`. -/
theorem nonempty_algEquiv_dim3B38_iff {F : Type*} [Field F] {iRoot α α' : F}
    (hi : iRoot ^ 2 = -1) (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Nonempty (dim3B38Alg F iRoot α ≃ₙₐ[F] dim3B38Alg F iRoot α') ↔ α' = α := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
  obtain ⟨x₁, x₂, _, hx₂, _, _, _, h31, hu, hv⟩ := exists_i2_invariants_of_algEquiv hi
    (t₁ := .O 1) rfl (by simp) (dim3B38_eq_tpl _ _) (dim3B38_eq_tpl _ _)
    ((isBlockTraceMatrix_dim3B38_iff α).mpr hα) ((isBlockTraceMatrix_dim3B38_iff α').mpr hα') φ
  have hu' : α' = x₂ ^ 2 * α := by simpa using hu
  have hv' : α' = x₂ ^ 2 / (2 * x₁ - 1) * α := by simpa using hv
  have hlam1 : 2 * x₁ - 1 = 1 := inv_eq_one.mp (mul_right_cancel₀ hα
    (mul_left_cancel₀ (pow_ne_zero 2 hx₂) (by linear_combination hu'.symm.trans hv'))).symm
  have hx₂1 : x₂ = 1 := inv_eq_one.mp (by rw [hlam1, one_mul, one_div] at h31; exact h31.symm)
  rw [hu', hx₂1]; ring

/-- Rigidity of `B_{3,9}^±` (`ringChar F ≠ 2`, `iRoot² = -1`):
`B_{3,9}^{pos} ≅ B_{3,9}^{pos'}` iff `pos' = pos`. -/
theorem nonempty_algEquiv_dim3B39_iff {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) (pos pos' : Bool) :
    Nonempty (dim3B39Alg F iRoot pos ≃ₙₐ[F] dim3B39Alg F iRoot pos') ↔ pos' = pos := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
  obtain ⟨_, x₂, _, hx₂, _, _, _, _, hu, _⟩ := exists_i2_invariants_of_algEquiv hi (t₁ := .O 1)
    rfl (by simp) (dim3B39_eq_tpl _ _) (dim3B39_eq_tpl _ _)
    (isBlockTraceMatrix_dim3B39 iRoot pos) (isBlockTraceMatrix_dim3B39 iRoot pos') φ
  cases pos <;> cases pos'
  · rfl
  · exfalso; simp only [↓reduceIte, Bool.false_eq_true] at hu
    exact mul_ne_zero (pow_ne_zero 2 hx₂) (two_ne_zero_of_ne_two hchar)
      (by linear_combination -hu + (1 + x₂ ^ 2) * hi)
  · exfalso; simp only [↓reduceIte, Bool.false_eq_true] at hu
    exact two_ne_zero_of_ne_two hchar (by linear_combination hu + (1 + x₂ ^ 2) * hi)
  · rfl

/-- `B_{3,9}^+` and `B_{3,9}^-` are non-isomorphic (`ringChar F ≠ 2`, `iRoot² = -1`). -/
theorem isEmpty_algEquiv_dim3B39_true_false {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    IsEmpty (dim3B39Alg F iRoot true ≃ₙₐ[F] dim3B39Alg F iRoot false) :=
  ⟨fun φ ↦ Bool.false_ne_true ((nonempty_algEquiv_dim3B39_iff hchar hi true false).mp ⟨φ⟩)⟩

/-- `B_{3,8}^α` (`α ≠ 0`) and `B_{3,9}^±` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B38_dim3B39 {F : Type*} [Field F] {iRoot α : F} (hi : iRoot ^ 2 = -1)
    (hα : α ≠ 0) (pos : Bool) :
    IsEmpty (dim3B38Alg F iRoot α ≃ₙₐ[F] dim3B39Alg F iRoot pos) := ⟨fun φ ↦ by
  obtain ⟨_, x₂, h2x, hx₂, _, _, _, _, hu, hv⟩ := exists_i2_invariants_of_algEquiv hi (t₁ := .O 1)
    rfl (by simp) (dim3B38_eq_tpl _ _) (dim3B39_eq_tpl _ _)
    ((isBlockTraceMatrix_dim3B38_iff α).mpr hα) (isBlockTraceMatrix_dim3B39 iRoot pos) φ
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at hv
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hx₂) (sub_ne_zero.mpr h2x)) hα
      (by linear_combination -hv + hi)
  · simp only [↓reduceIte, mul_zero, add_zero] at hu
    exact mul_ne_zero (pow_ne_zero 2 hx₂) hα (by linear_combination -hu + hi)⟩

/-- `B_{3,8}^α` (`α ≠ 0`) and `B_{3,10}` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B38_dim3B310 {F : Type*} [Field F] {iRoot α : F} (hi : iRoot ^ 2 = -1)
    (hα : α ≠ 0) : IsEmpty (dim3B38Alg F iRoot α ≃ₙₐ[F] dim3B310Alg F iRoot) :=
  isEmpty_algEquiv_i2_of_a31_one_zero hi (t₁ := .O 1) rfl (by simp) (dim3B38_eq_tpl _ _)
    (dim3B310_eq_tpl _) ((isBlockTraceMatrix_dim3B38_iff α).mpr hα) (isBlockTraceMatrix_dim3B310 hi)

/-- `B_{3,8}^α` (`α ≠ 0`) and `B_{3,11}` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B38_dim3B311 {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot α : F} (hi : iRoot ^ 2 = -1) (hα : α ≠ 0) :
    IsEmpty (dim3B38Alg F iRoot α ≃ₙₐ[F] dim3B311Alg F iRoot) :=
  isEmpty_algEquiv_i2_of_a31_one_zero hi (t₁ := .O 1) rfl (by simp) (dim3B38_eq_tpl _ _)
    (dim3B311_eq_tpl _) ((isBlockTraceMatrix_dim3B38_iff α).mpr hα)
    (isBlockTraceMatrix_dim3B311 hchar hi)

/-- `B_{3,9}^±` and `B_{3,10}` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B39_dim3B310 {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (pos : Bool) : IsEmpty (dim3B39Alg F iRoot pos ≃ₙₐ[F] dim3B310Alg F iRoot) :=
  isEmpty_algEquiv_i2_of_a31_one_zero hi (t₁ := .O 1) rfl (by simp) (dim3B39_eq_tpl _ _)
    (dim3B310_eq_tpl _) (isBlockTraceMatrix_dim3B39 iRoot pos) (isBlockTraceMatrix_dim3B310 hi)

/-- `B_{3,9}^±` and `B_{3,11}` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B39_dim3B311 {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) (pos : Bool) :
    IsEmpty (dim3B39Alg F iRoot pos ≃ₙₐ[F] dim3B311Alg F iRoot) :=
  isEmpty_algEquiv_i2_of_a31_one_zero hi (t₁ := .O 1) rfl (by simp) (dim3B39_eq_tpl _ _)
    (dim3B311_eq_tpl _) (isBlockTraceMatrix_dim3B39 iRoot pos)
    (isBlockTraceMatrix_dim3B311 hchar hi)

/-- `B_{3,10}` and `B_{3,11}` are non-isomorphic (`ringChar F ≠ 2`, `iRoot² = -1`). -/
theorem isEmpty_algEquiv_dim3B310_dim3B311 {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    IsEmpty (dim3B310Alg F iRoot ≃ₙₐ[F] dim3B311Alg F iRoot) := ⟨fun φ ↦ by
  obtain ⟨_, x₂, h2x, hx₂, _, _, _, _, _, hv⟩ := exists_i2_invariants_of_algEquiv hi (t₁ := .O 1)
    rfl (by simp) (dim3B310_eq_tpl _) (dim3B311_eq_tpl _)
    (isBlockTraceMatrix_dim3B310 hi) (isBlockTraceMatrix_dim3B311 hchar hi) φ
  exact div_ne_zero (pow_ne_zero 2 hx₂) (sub_ne_zero.mpr h2x) (by linear_combination -hv + hi)⟩

/-- Rigidity of `B_{3,12}^{α, β}` (`ringChar F ≠ 2`, `iRoot² = -1`): for valid parameters,
`B_{3,12}^{α, β} ≅ B_{3,12}^{α', β'}` iff `α' = α ∧ β' = β`. -/
theorem nonempty_algEquiv_dim3B312_iff {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot α β α' β' : F} (hi : iRoot ^ 2 = -1) (h : α ≠ 1 ∨ β ≠ iRoot)
    (h' : α' ≠ 1 ∨ β' ≠ iRoot) :
    Nonempty (dim3B312Alg F iRoot α β ≃ₙₐ[F] dim3B312Alg F iRoot α' β') ↔ α' = α ∧ β' = β := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
  obtain ⟨x₁, x₂, _, _, hAut₁, ha13, ha23, h31, _, _⟩ := exists_i2_invariants_of_algEquiv hi
    (t₁ := .E 1) rfl (by simp) (dim3B312_eq_tpl _ _ _) (dim3B312_eq_tpl _ _ _)
    ((isBlockTraceMatrix_dim3B312_iff iRoot α β).mpr h)
    ((isBlockTraceMatrix_dim3B312_iff iRoot α' β').mpr h') φ
  have hx₂1 : x₂ = 1 := eq_one_of_isBlockAutMatrix_E1_i2 hAut₁; subst hx₂1
  have hlam1 : 2 * x₁ - 1 = 1 := by simpa using h31.symm
  have hx₁ : x₁ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * (x₁ - 1) = 0 by
    linear_combination hlam1)).resolve_left (two_ne_zero_of_ne_two hchar))
  subst hx₁; rw [hlam1] at ha13 ha23
  exact ⟨by simpa using ha13, by simpa using ha23⟩

/-- Rigidity of `B_{3,13}^α`: `B_{3,13}^α ≅ B_{3,13}^{α'}` iff `α' = α`. -/
theorem nonempty_algEquiv_dim3B313_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (α α' : F) : Nonempty (dim3B313Alg F iRoot α ≃ₙₐ[F] dim3B313Alg F iRoot α') ↔ α' = α := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
  obtain ⟨_, x₂, _, _, hAut₁, _, _, _, hu, _⟩ := exists_i2_invariants_of_algEquiv hi (t₁ := .E 1)
    rfl (by simp) (dim3B313_eq_tpl _ _) (dim3B313_eq_tpl _ _)
    (isBlockTraceMatrix_dim3B313 iRoot α) (isBlockTraceMatrix_dim3B313 iRoot α') φ
  have hx₂1 : x₂ = 1 := eq_one_of_isBlockAutMatrix_E1_i2 hAut₁; subst hx₂1; simpa using hu

/-- Every element of `G(I₂, E₁)` fixes `dim3B315Matrix F iRoot α` pointwise. -/
theorem traceAction_dim3B315_eq_self {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (α : F) {g : GL (BlockIdx [.I 2, .E 1]) F} (hg : g ∈ traceGroup F iRoot [.I 2, .E 1]) :
    traceAction g ((dim3B315Matrix F iRoot α).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm) =
      (dim3B315Matrix F iRoot α).submatrix (blockIdxEquivFinThreeI2 rfl).symm
        (blockIdxEquivFinThreeI2 rfl).symm := by
  obtain ⟨x₁, x₂, h2x, hx₂, rfl, hAut₁⟩ := eq_i2BlockGL_of_mem_traceGroup hi rfl hg
  have hx₂1 : x₂ = 1 := eq_one_of_isBlockAutMatrix_E1_i2 hAut₁; subst hx₂1
  have hlam : 2 * x₁ - 1 ≠ 0 := sub_ne_zero.mpr h2x
  rw [dim3B315_eq_tpl, traceAction_i2BlockGL_i2BlockMat rfl hi h2x hx₂]
  have h1 : (iRoot * (-α * iRoot) * (x₁ - 1) + α * x₁) * (1 : F) ^ 2 / (2 * x₁ - 1) = α := by
    rw [div_eq_iff hlam]; linear_combination -α * (x₁ - 1) * hi
  have h2 : (iRoot * α * (1 - x₁) + (-α * iRoot) * x₁) * (1 : F) ^ 2 / (2 * x₁ - 1) =
      -α * iRoot := by rw [div_eq_iff hlam]; ring
  rw [h1, h2, zero_mul, zero_div, mul_one]

/-- Rigidity of `B_{3,15}^α` (`iRoot² = -1`): `B_{3,15}^α ≅ B_{3,15}^{α'}` iff `α' = α`. -/
theorem nonempty_algEquiv_dim3B315_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (α α' : F) : Nonempty (dim3B315Alg F iRoot α ≃ₙₐ[F] dim3B315Alg F iRoot α') ↔ α' = α := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
  let e := (blockIdxEquivFinThreeI2 (t₁ := .E 1) rfl).symm
  have hval : ∀ t ∈ ([CanonicalRankOneType.I 2, .E 1]), t.IsValid := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp
  obtain ⟨g, hg, hact⟩ := (equiv_colOfMatrix_iff_exists_traceGroup hi hval
    (isBlockTraceMatrix_dim3B315 iRoot α) (isBlockTraceMatrix_dim3B315 iRoot α')).mp
    ⟨(colOfMatrixSubmatrixEquiv e _).trans (φ.trans (colOfMatrixSubmatrixEquiv e _).symm)⟩
  rw [traceAction_dim3B315_eq_self hi α hg] at hact
  have h02 : α = α' := by
    simpa [e] using congrArg (fun N ↦ N (blockIdxEquivFinThreeI2 rfl 0)
      (blockIdxEquivFinThreeI2 rfl 2)) hact
  exact h02.symm

/-- `B_{3,12}^{α, β}` and `B_{3,13}^γ` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B312_dim3B313 {F : Type*} [Field F] {iRoot α β γ : F}
    (hi : iRoot ^ 2 = -1) (h : α ≠ 1 ∨ β ≠ iRoot) :
    IsEmpty (dim3B312Alg F iRoot α β ≃ₙₐ[F] dim3B313Alg F iRoot γ) :=
  isEmpty_algEquiv_i2_of_a31_one_zero hi (t₁ := .E 1) rfl (by simp) (dim3B312_eq_tpl _ _ _)
    (dim3B313_eq_tpl _ _) ((isBlockTraceMatrix_dim3B312_iff iRoot α β).mpr h)
    (isBlockTraceMatrix_dim3B313 iRoot γ)

/-- `B_{3,12}^{α, β}` and `B_{3,14}` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B312_dim3B314 {F : Type*} [Field F] {iRoot α β : F}
    (hi : iRoot ^ 2 = -1) (h : α ≠ 1 ∨ β ≠ iRoot) :
    IsEmpty (dim3B312Alg F iRoot α β ≃ₙₐ[F] dim3B314Alg F iRoot) :=
  isEmpty_algEquiv_i2_of_a31_one_zero hi (t₁ := .E 1) rfl (by simp) (dim3B312_eq_tpl _ _ _)
    (dim3B314_eq_tpl _) ((isBlockTraceMatrix_dim3B312_iff iRoot α β).mpr h)
    (isBlockTraceMatrix_dim3B314 iRoot)

/-- `B_{3,12}^{α, β}` and `B_{3,15}^γ` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B312_dim3B315 {F : Type*} [Field F] {iRoot α β γ : F}
    (hi : iRoot ^ 2 = -1) (h : α ≠ 1 ∨ β ≠ iRoot) :
    IsEmpty (dim3B312Alg F iRoot α β ≃ₙₐ[F] dim3B315Alg F iRoot γ) :=
  isEmpty_algEquiv_i2_of_a31_one_zero hi (t₁ := .E 1) rfl (by simp) (dim3B312_eq_tpl _ _ _)
    (dim3B315_eq_tpl _ _) ((isBlockTraceMatrix_dim3B312_iff iRoot α β).mpr h)
    (isBlockTraceMatrix_dim3B315 iRoot γ)

/-- `B_{3,13}^α` (`α ≠ 0`) and `B_{3,14}` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B313_dim3B314 {F : Type*} [Field F] {iRoot α : F}
    (hi : iRoot ^ 2 = -1) (hα : α ≠ 0) :
    IsEmpty (dim3B313Alg F iRoot α ≃ₙₐ[F] dim3B314Alg F iRoot) := ⟨fun φ ↦ by
  obtain ⟨_, x₂, _, _, hAut₁, _, _, _, hu, _⟩ := exists_i2_invariants_of_algEquiv hi (t₁ := .E 1)
    rfl (by simp) (dim3B313_eq_tpl _ _) (dim3B314_eq_tpl _)
    (isBlockTraceMatrix_dim3B313 iRoot α) (isBlockTraceMatrix_dim3B314 iRoot) φ
  have hx₂1 : x₂ = 1 := eq_one_of_isBlockAutMatrix_E1_i2 hAut₁; subst hx₂1
  exact hα (by linear_combination -hu + hi)⟩

/-- `B_{3,13}^α` (`α ≠ 0`) and `B_{3,15}^γ` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B313_dim3B315 {F : Type*} [Field F] {iRoot α γ : F}
    (hi : iRoot ^ 2 = -1) (hα : α ≠ 0) :
    IsEmpty (dim3B313Alg F iRoot α ≃ₙₐ[F] dim3B315Alg F iRoot γ) := ⟨fun φ ↦ by
  obtain ⟨_, x₂, h2x, _, hAut₁, _, _, _, _, hv⟩ := exists_i2_invariants_of_algEquiv hi (t₁ := .E 1)
    rfl (by simp) (dim3B313_eq_tpl _ _) (dim3B315_eq_tpl _ _)
    (isBlockTraceMatrix_dim3B313 iRoot α) (isBlockTraceMatrix_dim3B315 iRoot γ) φ
  have hx₂1 : x₂ = 1 := eq_one_of_isBlockAutMatrix_E1_i2 hAut₁; subst hx₂1
  exact mul_ne_zero (div_ne_zero one_ne_zero (sub_ne_zero.mpr h2x)) hα
    (by linear_combination -hv + γ * hi)⟩

/-- `B_{3,14}` and `B_{3,15}^α` are non-isomorphic (`ringChar F ≠ 2`, `iRoot² = -1`). -/
theorem isEmpty_algEquiv_dim3B314_dim3B315 {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) (α : F) :
    IsEmpty (dim3B314Alg F iRoot ≃ₙₐ[F] dim3B315Alg F iRoot α) := ⟨fun φ ↦ by
  obtain ⟨x₁, x₂, h2x, _, hAut₁, _, _, _, _, hv⟩ := exists_i2_invariants_of_algEquiv hi (t₁ := .E 1)
    rfl (by simp) (dim3B314_eq_tpl _) (dim3B315_eq_tpl _ _)
    (isBlockTraceMatrix_dim3B314 iRoot) (isBlockTraceMatrix_dim3B315 iRoot α) φ
  have hx₂1 : x₂ = 1 := eq_one_of_isBlockAutMatrix_E1_i2 hAut₁; subst hx₂1
  exact mul_ne_zero (div_ne_zero one_ne_zero (sub_ne_zero.mpr h2x))
    (two_ne_zero_of_ne_two hchar) (by linear_combination -hv + α * hi + 1 / (2 * x₁ - 1) * hi)⟩

end Papers.arxiv_2303_00862
