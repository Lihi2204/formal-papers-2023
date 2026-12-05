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

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.BlockNormalForm
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.DeltaTrace
public import Papers.arxiv_2303_00862.Dim2Classification
public import Papers.arxiv_2303_00862.RankOneAutomorphisms
public import Papers.arxiv_2303_00862.RankOneModels
public import Papers.arxiv_2303_00862.RankOneOrder
public import Papers.arxiv_2303_00862.TraceGroup
public import Papers.arxiv_2303_00862.TraceOrbits

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Classification: Case `δ = (2, 1)`, Subcases `O₂` and `E₂`

Formalization of Section 4.2 subcases `(O₂, O₁)`, `(O₂, E₁)`, `(E₂, O₁)`, and `(E₂, E₁)` of
Calderón Martín, Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras*
(`arXiv:2303.00862v1`, lines 1147–1329 and 1507–1569), proved under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2303.00862v1`):
  - Subcase `(O₂, O₁)` (lines 1151–1201, 1510–1523): `dim3B31Matrix`, `dim3B32Matrix`, orbit
    reduction, and `isEmpty_algEquiv_dim3B31_dim3B32`.
  - Subcase `(O₂, E₁)` (lines 1204–1253, 1527–1541): `dim3B33Matrix`, `dim3B34Matrix`, orbit
    reduction, `isEmpty_algEquiv_dim3B33_dim3B34`, and `nonempty_algEquiv_dim3B33_iff`.
  - Subcase `(E₂, O₁)` (lines 1255–1297, 1543–1560): `dim3B35Matrix`, `dim3B36Matrix`, orbit
    reduction, `isEmpty_algEquiv_dim3B35_dim3B36`, `nonempty_algEquiv_dim3B35_iff`, and
    `nonempty_algEquiv_dim3B36_iff`.
  - Subcase `(E₂, E₁)` (lines 1301–1329, 1564–1568): `dim3B37Matrix`, orbit reduction, and
    `nonempty_algEquiv_dim3B37_iff`.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. Reindexing `Fin 3 ≃ BlockIdx [t₀, t₁]` and `IsBlockTraceMatrix` bridge -/

/-- Canonical equivalence `Fin 3 ≃ BlockIdx [t₀, t₁]` when `t₀.dim = 2` and `t₁.dim = 1`. -/
def blockIdxEquivFinThree21 {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) :
    Fin 3 ≃ BlockIdx [t₀, t₁] where
  toFun
    | ⟨0, _⟩ => ⟨0, ⟨0, by simp [h₀]⟩⟩
    | ⟨1, _⟩ => ⟨0, ⟨1, by simp [h₀]⟩⟩
    | ⟨2, _⟩ => ⟨1, ⟨0, by simp [h₁]⟩⟩
  invFun
    | ⟨⟨0, _⟩, j⟩ => ⟨j.val, by have := j.isLt; simp [h₀] at this; omega⟩
    | ⟨⟨1, _⟩, _⟩ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨k, j⟩ ↦ by
    match k with
    | ⟨0, _⟩ =>
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨n + 2, hlt⟩ => exfalso; simp [h₀] at hlt
    | ⟨1, _⟩ =>
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨n + 1, hlt⟩ => exfalso; simp [h₁] at hlt

@[simp, grind =] theorem blockIdxEquivFinThree21_zero {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) :
    blockIdxEquivFinThree21 h₀ h₁ 0 = ⟨0, ⟨0, by simp [h₀]⟩⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinThree21_one {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) :
    blockIdxEquivFinThree21 h₀ h₁ 1 = ⟨0, ⟨1, by simp [h₀]⟩⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinThree21_two {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) :
    blockIdxEquivFinThree21 h₀ h₁ 2 = ⟨1, ⟨0, by simp [h₁]⟩⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinThree21_symm_zero {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) (j : Fin ([t₀, t₁].get 0).dim) :
    (blockIdxEquivFinThree21 h₀ h₁).symm ⟨0, j⟩ =
      ⟨j.val, by have := j.isLt; simp [h₀] at this; omega⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinThree21_symm_one {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) (j : Fin ([t₀, t₁].get 1).dim) :
    (blockIdxEquivFinThree21 h₀ h₁).symm ⟨1, j⟩ = 2 := (rfl)

private theorem fin_one_eq_zero {n : ℕ} (hn : n = 1) (i : Fin n) : i = ⟨0, by omega⟩ :=
  Fin.ext (by have := i.isLt; omega)

private theorem ext_blockIdx_finThree21 {F : Type*} {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {M N : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (h : ∀ i j : Fin 3, M (blockIdxEquivFinThree21 h₀ h₁ i) (blockIdxEquivFinThree21 h₀ h₁ j) =
      N (blockIdxEquivFinThree21 h₀ h₁ i) (blockIdxEquivFinThree21 h₀ h₁ j)) : M = N := by
  ext p q
  rw [← (blockIdxEquivFinThree21 h₀ h₁).apply_symm_apply p,
    ← (blockIdxEquivFinThree21 h₀ h₁).apply_symm_apply q]
  exact h _ _

private theorem finrank_span_pair_map {F A B : Type*} [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (φ : A ≃ₙₐ[F] B) (x y : A) :
    Module.finrank F (Submodule.span F {φ x, φ y}) =
      Module.finrank F (Submodule.span F {x, y}) := by
  let e := NonAssocAlgebra.toLinearEquiv φ
  rw [← show (Submodule.span F {x, y}).map e.toLinearMap = Submodule.span F {φ x, φ y} by
      rw [Submodule.map_span, Set.image_pair]; rfl,
    (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]

private theorem finrank_span_pair_fin_three_iff {F : Type*} [Field F]
    (M : Matrix (Fin 3) (Fin 3) F) :
    Module.finrank F (Submodule.span F
      {colStdBasis M 0 * colStdBasis M 0, colStdBasis M 2 * colStdBasis M 2}) = 2 ↔
      ∃ r₁ r₂ : Fin 3, M r₁ 0 * M r₂ 2 ≠ M r₂ 0 * M r₁ 2 := by
  let v₀ := colStdBasis M 0 * colStdBasis M 0; let v₂ := colStdBasis M 2 * colStdBasis M 2
  have hv₀ (k : Fin 3) : v₀ k = M k 0 := colStdBasis_mul_self_apply M 0 k
  have hv₂ (k : Fin 3) : v₂ k = M k 2 := colStdBasis_mul_self_apply M 2 k
  refine ⟨fun hdim ↦ ?_, fun ⟨r₁, r₂, hdet⟩ ↦ ?_⟩
  · by_contra! hall
    have hle {w : colOfMatrix M} (h0 : v₀ ∈ Submodule.span F {w})
        (h2 : v₂ ∈ Submodule.span F {w}) : False := by
      have hm := Submodule.finrank_mono (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h0, h2⟩))
      have hw : Module.finrank F (Submodule.span F {w}) ≤ 1 :=
        Or.elim (eq_or_ne w 0) (fun h ↦ by
          rw [h, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1)
          fun h ↦ (finrank_span_singleton h).le
      change Module.finrank F (Submodule.span F {v₀, v₂}) = 2 at hdim; omega
    rcases eq_or_ne v₀ 0 with hv0 | hv0
    · exact hle (hv0 ▸ Submodule.zero_mem _) (Submodule.mem_span_singleton_self _)
    · obtain ⟨a, ha⟩ : ∃ a : Fin 3, M a 0 ≠ 0 := by
        by_contra! h; exact hv0 (funext fun k ↦ (hv₀ k).trans (h k))
      have hsmul : M a 0 • v₂ = M a 2 • v₀ := funext fun k ↦ by
        simp only [colOfMatrix_smul_apply, hv₀, hv₂]; linear_combination hall a k
      exact hle (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton.mpr
        ⟨(M a 0)⁻¹ * M a 2, by rw [mul_smul, ← hsmul, inv_smul_smul₀ ha]⟩)
  · have hli : LinearIndependent F ![v₀, v₂] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h1 := congrFun hg r₁; have h2 := congrFun hg r₂; have hd := sub_ne_zero.mpr hdet
      simp only [Fin.sum_univ_two, colOfMatrix_add_apply, colOfMatrix_smul_apply,
        colOfMatrix_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv₀, hv₂] at h1 h2
      fin_cases i <;> exact (mul_eq_zero.mp (by first
        | exact show g 0 * (M r₁ 0 * M r₂ 2 - M r₂ 0 * M r₁ 2) = 0 by
            linear_combination M r₂ 2 * h1 - M r₁ 2 * h2
        | exact show g 1 * (M r₁ 0 * M r₂ 2 - M r₂ 0 * M r₁ 2) = 0 by
            linear_combination M r₁ 0 * h2 - M r₂ 0 * h1)).resolve_right hd
    rw [← show Set.range ![v₀, v₂] = {v₀, v₂} by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm],
      finrank_span_eq_card hli, Fintype.card_fin]

/-- Criterion for a `3 × 3` matrix reindexed along `blockIdxEquivFinThree21` to satisfy
`IsBlockTraceMatrix F iRoot [t₀, t₁]`. -/
theorem isBlockTraceMatrix_finThree21_submatrix {F : Type*} [Field F] (iRoot : F)
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {M : Matrix (Fin 3) (Fin 3) F}
    (hd₀ : ∀ i j : Fin 2, M i.castSucc j.castSucc =
      t₀.toMatrix F iRoot (Fin.cast h₀.symm i) (Fin.cast h₀.symm j))
    (hd₁ : M 2 2 = t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩)
    (hrep : ∀ r : Fin 3, M r 0 = M r 1)
    (hminor : ∃ r₁ r₂ : Fin 3, M r₁ 0 * M r₂ 2 ≠ M r₂ 0 * M r₁ 2) :
    IsBlockTraceMatrix F iRoot [t₀, t₁]
      (M.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm (blockIdxEquivFinThree21 h₀ h₁).symm) := by
  let e := blockIdxEquivFinThree21 h₀ h₁
  let φ := colOfMatrixSubmatrixEquiv e.symm M
  have hcol01 : colStdBasis M 1 * colStdBasis M 1 = colStdBasis M 0 * colStdBasis M 0 :=
    funext fun r ↦ by rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply, hrep r]
  refine isBlockTraceMatrix_iff.mpr ⟨fun k i j ↦ ?_, hasRepeatedBlockCols_iff.mpr
    fun p k j₁ j₂ ↦ ?_, (NonAssocAlgebra.isNonDegenerate_congr φ).mpr
    ((isNonDegenerate_colOfMatrix_iff M).mpr fun j ↦ ?_), fun k₁ k₂ hk j₁ j₂ ↦ ?_⟩
  · match k with
    | ⟨0, _⟩ =>
      have hi : i.val < 2 := by simpa [h₀] using i.isLt
      have hj : j.val < 2 := by simpa [h₀] using j.isLt
      simpa [e, blockIdxEquivFinThree21] using hd₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩
    | ⟨1, _⟩ =>
      rw [fin_one_eq_zero (by simpa using h₁) i, fin_one_eq_zero (by simpa using h₁) j]
      simpa [e, blockIdxEquivFinThree21] using hd₁
  · match k with
    | ⟨0, _⟩ =>
      have h1 : j₁.val = 0 ∨ j₁.val = 1 := by have := j₁.isLt; simp [h₀] at this; omega
      have h2 : j₂.val = 0 ∨ j₂.val = 1 := by have := j₂.isLt; simp [h₀] at this; omega
      rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
        simp [Matrix.submatrix_apply, blockIdxEquivFinThree21, h1', h2', hrep]
    | ⟨1, _⟩ =>
      rw [fin_one_eq_zero (by simpa using h₁) j₁, fin_one_eq_zero (by simpa using h₁) j₂]
  · rcases hminor with ⟨r₁, r₂, hdet⟩
    match j with
    | ⟨0, _⟩ =>
      by_contra! h0
      exact hdet (by rw [show M r₁ 0 = 0 from h0 r₁, show M r₂ 0 = 0 from h0 r₂]; ring)
    | ⟨1, _⟩ =>
      by_contra! h0
      exact hdet (by rw [hrep r₁, hrep r₂, show M r₁ 1 = 0 from h0 r₁,
        show M r₂ 1 = 0 from h0 r₂]; ring)
    | ⟨2, _⟩ =>
      by_contra! h0
      exact hdet (by rw [show M r₁ 2 = 0 from h0 r₁, show M r₂ 2 = 0 from h0 r₂]; ring)
  · rw [← finrank_span_pair_map φ, map_mul φ, map_mul φ, colOfMatrixSubmatrixEquiv_basis,
      colOfMatrixSubmatrixEquiv_basis]
    have h0j {isLt : 0 < [t₀, t₁].length} (j : Fin ([t₀, t₁].get ⟨0, isLt⟩).dim) :
        colStdBasis M (e.symm ⟨⟨0, isLt⟩, j⟩) * colStdBasis M (e.symm ⟨⟨0, isLt⟩, j⟩) =
          colStdBasis M 0 * colStdBasis M 0 := by
      have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; simp [h₀] at this; omega
      rcases hj with h | h
      · have h' : e.symm ⟨⟨0, isLt⟩, j⟩ = 0 := Fin.ext h; rw [h']
      · have h' : e.symm ⟨⟨0, isLt⟩, j⟩ = 1 := Fin.ext h; rw [h', hcol01]
    have h1j {isLt : 1 < [t₀, t₁].length} (j : Fin ([t₀, t₁].get ⟨1, isLt⟩).dim) :
        e.symm ⟨⟨1, isLt⟩, j⟩ = 2 := rfl
    match k₁, k₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (hk rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => rw [h0j j₁, h1j j₂]; exact (finrank_span_pair_fin_three_iff M).mpr hminor
    | ⟨1, _⟩, ⟨0, _⟩ =>
      rw [h1j j₁, h0j j₂, Set.pair_comm]; exact (finrank_span_pair_fin_three_iff M).mpr hminor
    | ⟨1, _⟩, ⟨1, _⟩ => exact (hk rfl).elim

private theorem isBlockTraceMatrix_finThree21_entries {F : Type*} [Field F] {iRoot : F}
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁] M) :
    let e := blockIdxEquivFinThree21 h₀ h₁
    (∀ i j : Fin 2, M (e i.castSucc) (e j.castSucc) =
      t₀.toMatrix F iRoot (Fin.cast h₀.symm i) (Fin.cast h₀.symm j)) ∧
    M (e 2) (e 2) = t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩ ∧
    (∀ r : Fin 3, M (e r) (e 0) = M (e r) (e 1)) ∧
    (∃ r₁ r₂ : Fin 3, M (e r₁) (e 0) * M (e r₂) (e 2) ≠ M (e r₂) (e 0) * M (e r₁) (e 2)) := by
  let e := blockIdxEquivFinThree21 h₀ h₁; let φ := colOfMatrixSubmatrixEquiv e M
  have hM' := isBlockTraceMatrix_iff.mp hM
  refine ⟨fun i j ↦ ?_, hM'.1 1 ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩,
    fun r ↦ (hasRepeatedBlockCols_iff.mp hM'.2.1) (e r) 0 ⟨0, by simp [h₀]⟩ ⟨1, by simp [h₀]⟩,
    (finrank_span_pair_fin_three_iff (M.submatrix e e)).mp ?_⟩
  · fin_cases i <;> fin_cases j <;> exact hM'.1 0 _ _
  · rw [← finrank_span_pair_map φ, map_mul φ, map_mul φ, colOfMatrixSubmatrixEquiv_basis,
      colOfMatrixSubmatrixEquiv_basis]
    exact hM'.2.2.2 0 1 (by simp) ⟨0, by simp [h₀]⟩ ⟨0, by simp [h₁]⟩

private theorem deltaTrace_finThree21_of_isBlockTraceMatrix {F : Type*} [Field F]
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀ = .O 2 ∨ t₀ = .E 2) (h₁ : t₁ = .O 1 ∨ t₁ = .E 1)
    {M : Matrix (Fin 3) (Fin 3) F}
    (hd₀ : ∀ i j : Fin 2, M i.castSucc j.castSucc =
      t₀.toMatrix F 0 (Fin.cast (by rcases h₀ with rfl | rfl <;> rfl) i)
        (Fin.cast (by rcases h₀ with rfl | rfl <;> rfl) j))
    (hd₁ : M 2 2 = t₁.toMatrix F 0 ⟨0, by rcases h₁ with rfl | rfl <;> decide⟩
      ⟨0, by rcases h₁ with rfl | rfl <;> decide⟩)
    (hrep : ∀ r : Fin 3, M r 0 = M r 1)
    (hminor : ∃ r₁ r₂ : Fin 3, M r₁ 0 * M r₂ 2 ≠ M r₂ 0 * M r₁ 2) :
    deltaTrace F (colOfMatrix M) = [t₀, t₁] := by
  have hdim₀ : t₀.dim = 2 := by rcases h₀ with rfl | rfl <;> rfl
  have hdim₁ : t₁.dim = 1 := by rcases h₁ with rfl | rfl <;> rfl
  have hge : rankOneTypeGE t₀ t₁ := by
    rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> decide
  have hM' := isBlockTraceMatrix_finThree21_submatrix (0 : F) hdim₀ hdim₁ hd₀ hd₁ hrep hminor
  have hE := isStandardDecomp_blockSubmodule (fun _ ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> [rcases h₀ with rfl | rfl; rcases h₁ with rfl | rfl] <;> simp) hM'
  have htag_k (k : Fin 2) :
      canonicalRankOneType F (AssocAlg hE.isInternal k) = ([t₀, t₁] : List _).get k :=
    (canonicalRankOneType_congr (assocAlgEquivBlockToAlg (isBlockTraceMatrix_iff.mp hM').1 k)).trans
      (by fin_cases k <;> [rcases h₀ with rfl | rfl; rcases h₁ with rfl | rfl] <;> first
        | exact canonicalRankOneType_matZeroAlg F _
        | exact canonicalRankOneType_matEAlg F (by decide))
  rw [← deltaTrace_congr (colOfMatrixSubmatrixEquiv (blockIdxEquivFinThree21 hdim₀ hdim₁).symm M),
    deltaTrace_eq_decompDeltaTrace (isEvolutionAlgebra_colOfMatrix _)
      (isBlockTraceMatrix_iff.mp hM').2.2.1 hE]
  have hperm : (decompDeltaTrace F hE.isInternal).Perm [t₀, t₁] := Multiset.coe_eq_coe.mp (by
    rw [decompDeltaTrace_def, Multiset.sort_eq]
    exact congrArg Multiset.ofList (by simp [List.ofFn_succ, htag_k]))
  exact hperm.eq_of_pairwise' (decompDeltaTrace_sorted F hE.isInternal) (List.pairwise_cons.mpr
    ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ hge, List.pairwise_singleton _ _⟩)

/-! ### 2. Canonical models `B_{3,1}` through `B_{3,7}` and their invariants -/

/-- Column-convention structure matrix `[[0, 0, 0], [0, 0, 1], [1, 1, 0]]` of `B_{3,1}`. -/
def dim3B31Matrix (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 1 then (if j = 2 then 1 else 0) else if i = 2 then (if j = 2 then 0 else 1) else 0
theorem dim3B31Matrix_def (R : Type*) [Zero R] [One R] : dim3B31Matrix R =
    Matrix.of fun i j : Fin 3 ↦ if i = 1 then (if j = 2 then 1 else 0)
      else if i = 2 then (if j = 2 then 0 else 1) else 0 := (rfl)
@[simp, grind =] theorem dim3B31Matrix_apply {R : Type*} [Zero R] [One R] (i j : Fin 3) :
    dim3B31Matrix R i j = if i = 1 then (if j = 2 then 1 else 0)
      else if i = 2 then (if j = 2 then 0 else 1) else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,1}`. -/
abbrev dim3B31Alg (R : Type*) [Zero R] [One R] : Type _ := colOfMatrix (dim3B31Matrix R)

/-- Column-convention structure matrix `[[0, 0, 1], [0, 0, i], [1, 1, 0]]` of `B_{3,2}`. -/
def dim3B32Matrix (R : Type*) [Zero R] [One R] (iRoot : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then 1 else 0)
    else if i = 1 then (if j = 2 then iRoot else 0) else (if j = 2 then 0 else 1)
theorem dim3B32Matrix_def (R : Type*) [Zero R] [One R] (iRoot : R) : dim3B32Matrix R iRoot =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then 1 else 0)
      else if i = 1 then (if j = 2 then iRoot else 0) else (if j = 2 then 0 else 1) := (rfl)
@[simp, grind =] theorem dim3B32Matrix_apply {R : Type*} [Zero R] [One R] (iRoot : R)
    (i j : Fin 3) : dim3B32Matrix R iRoot i j = if i = 0 then (if j = 2 then 1 else 0)
      else if i = 1 then (if j = 2 then iRoot else 0) else (if j = 2 then 0 else 1) := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,2}`. -/
abbrev dim3B32Alg (R : Type*) [Zero R] [One R] (iRoot : R) : Type _ :=
  colOfMatrix (dim3B32Matrix R iRoot)

/-- Column-convention structure matrix `[[0, 0, 0], [0, 0, 1], [α, α, 1]]` of `B_{3,3}^α`. -/
def dim3B33Matrix (R : Type*) [Zero R] [One R] (α : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 1 then (if j = 2 then 1 else 0) else if i = 2 then (if j = 2 then 1 else α) else 0
theorem dim3B33Matrix_def (R : Type*) [Zero R] [One R] (α : R) : dim3B33Matrix R α =
    Matrix.of fun i j : Fin 3 ↦ if i = 1 then (if j = 2 then 1 else 0)
      else if i = 2 then (if j = 2 then 1 else α) else 0 := (rfl)
@[simp, grind =] theorem dim3B33Matrix_apply {R : Type*} [Zero R] [One R] (α : R) (i j : Fin 3) :
    dim3B33Matrix R α i j = if i = 1 then (if j = 2 then 1 else 0)
      else if i = 2 then (if j = 2 then 1 else α) else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,3}^α`. -/
abbrev dim3B33Alg (R : Type*) [Zero R] [One R] (α : R) : Type _ :=
  colOfMatrix (dim3B33Matrix R α)

/-- Column-convention structure matrix `[[0, 0, 1], [0, 0, i], [1, 1, 1]]` of `B_{3,4}`. -/
def dim3B34Matrix (R : Type*) [Zero R] [One R] (iRoot : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 2 then 1 else 0) else if i = 1 then (if j = 2 then iRoot else 0) else 1
theorem dim3B34Matrix_def (R : Type*) [Zero R] [One R] (iRoot : R) : dim3B34Matrix R iRoot =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then 1 else 0)
      else if i = 1 then (if j = 2 then iRoot else 0) else 1 := (rfl)
@[simp, grind =] theorem dim3B34Matrix_apply {R : Type*} [Zero R] [One R] (iRoot : R)
    (i j : Fin 3) : dim3B34Matrix R iRoot i j = if i = 0 then (if j = 2 then 1 else 0)
      else if i = 1 then (if j = 2 then iRoot else 0) else 1 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,4}`. -/
abbrev dim3B34Alg (R : Type*) [Zero R] [One R] (iRoot : R) : Type _ :=
  colOfMatrix (dim3B34Matrix R iRoot)

/-- Column-convention structure matrix `[[1, 1, α], [0, 0, β], [1, 1, 0]]` of `B_{3,5}^{α, β}`. -/
def dim3B35Matrix (R : Type*) [Zero R] [One R] (α β : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
    else if i = 1 then (if j = 2 then β else 0) else (if j = 2 then 0 else 1)
theorem dim3B35Matrix_def (R : Type*) [Zero R] [One R] (α β : R) : dim3B35Matrix R α β =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then β else 0) else (if j = 2 then 0 else 1) := (rfl)
@[simp, grind =] theorem dim3B35Matrix_apply {R : Type*} [Zero R] [One R] (α β : R)
    (i j : Fin 3) : dim3B35Matrix R α β i j = if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then β else 0) else (if j = 2 then 0 else 1) := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,5}^{α, β}`. -/
abbrev dim3B35Alg (R : Type*) [Zero R] [One R] (α β : R) : Type _ :=
  colOfMatrix (dim3B35Matrix R α β)

/-- Column-convention structure matrix `[[1, 1, α], [0, 0, 1], [0, 0, 0]]` of `B_{3,6}^α`. -/
def dim3B36Matrix (R : Type*) [Zero R] [One R] (α : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 2 then α else 1) else if i = 1 then (if j = 2 then 1 else 0) else 0
theorem dim3B36Matrix_def (R : Type*) [Zero R] [One R] (α : R) : dim3B36Matrix R α =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then 1 else 0) else 0 := (rfl)
@[simp, grind =] theorem dim3B36Matrix_apply {R : Type*} [Zero R] [One R] (α : R) (i j : Fin 3) :
    dim3B36Matrix R α i j = if i = 0 then (if j = 2 then α else 1)
      else if i = 1 then (if j = 2 then 1 else 0) else 0 := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,6}^α`. -/
abbrev dim3B36Alg (R : Type*) [Zero R] [One R] (α : R) : Type _ :=
  colOfMatrix (dim3B36Matrix R α)

/-- Column-convention structure matrix `[[1, 1, β], [0, 0, γ], [α, α, 1]]` of
`B_{3,7}^{α, β, γ}`. -/
def dim3B37Matrix (R : Type*) [Zero R] [One R] (α β γ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then β else 1)
    else if i = 1 then (if j = 2 then γ else 0) else (if j = 2 then 1 else α)
theorem dim3B37Matrix_def (R : Type*) [Zero R] [One R] (α β γ : R) : dim3B37Matrix R α β γ =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 2 then β else 1)
      else if i = 1 then (if j = 2 then γ else 0) else (if j = 2 then 1 else α) := (rfl)
@[simp, grind =] theorem dim3B37Matrix_apply {R : Type*} [Zero R] [One R] (α β γ : R)
    (i j : Fin 3) : dim3B37Matrix R α β γ i j = if i = 0 then (if j = 2 then β else 1)
      else if i = 1 then (if j = 2 then γ else 0) else (if j = 2 then 1 else α) := (rfl)
/-- The canonical 3-dimensional evolution algebra `B_{3,7}^{α, β, γ}`. -/
abbrev dim3B37Alg (R : Type*) [Zero R] [One R] (α β γ : R) : Type _ :=
  colOfMatrix (dim3B37Matrix R α β γ)

/-- `B_{3,1}` satisfies `IsBlockTraceMatrix` for `[O₂, O₁]`. -/
theorem isBlockTraceMatrix_dim3B31Matrix {F : Type*} [Field F] (iRoot : F) :
    IsBlockTraceMatrix F iRoot [.O 2, .O 1] ((dim3B31Matrix F).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) :=
  isBlockTraceMatrix_finThree21_submatrix iRoot rfl rfl
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨2, 1, by simp⟩
/-- `B_{3,1}` has `Δ`-trace `[O₂, O₁]`. -/
theorem deltaTrace_dim3B31Alg (F : Type*) [Field F] : deltaTrace F (dim3B31Alg F) = [.O 2, .O 1] :=
  deltaTrace_finThree21_of_isBlockTraceMatrix (.inl rfl) (.inl rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨2, 1, by simp⟩
/-- `B_{3,1}` has `δ`-index `[2, 1]`. -/
theorem deltaIndex_dim3B31Alg (F : Type*) [Field F] : deltaIndex F (dim3B31Alg F) = [2, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3B31Alg]; rfl

/-- `B_{3,2}` satisfies `IsBlockTraceMatrix` for `[O₂, O₁]`. -/
theorem isBlockTraceMatrix_dim3B32Matrix {F : Type*} [Field F] (iRoot : F) :
    IsBlockTraceMatrix F iRoot [.O 2, .O 1] ((dim3B32Matrix F iRoot).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) :=
  isBlockTraceMatrix_finThree21_submatrix iRoot rfl rfl
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨2, 0, by simp⟩
/-- `B_{3,2}` has `Δ`-trace `[O₂, O₁]`. -/
theorem deltaTrace_dim3B32Alg {F : Type*} [Field F] (iRoot : F) :
    deltaTrace F (dim3B32Alg F iRoot) = [.O 2, .O 1] :=
  deltaTrace_finThree21_of_isBlockTraceMatrix (.inl rfl) (.inl rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨2, 0, by simp⟩
/-- `B_{3,2}` has `δ`-index `[2, 1]`. -/
theorem deltaIndex_dim3B32Alg {F : Type*} [Field F] (iRoot : F) :
    deltaIndex F (dim3B32Alg F iRoot) = [2, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3B32Alg]; rfl

/-- `B_{3,3}^α` satisfies `IsBlockTraceMatrix` for `[O₂, E₁]` iff `α ≠ 0`. -/
theorem isBlockTraceMatrix_dim3B33Matrix_iff {F : Type*} [Field F] (iRoot : F) (α : F) :
    IsBlockTraceMatrix F iRoot [.O 2, .E 1] ((dim3B33Matrix F α).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) ↔ α ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun hα ↦ isBlockTraceMatrix_finThree21_submatrix iRoot rfl rfl (fun i j ↦
    by fin_cases i <;> fin_cases j <;> simp) (by simp) (fun r ↦ by fin_cases r <;> simp)
    ⟨2, 1, by simp [hα]⟩⟩
  obtain ⟨_, _, _, r₁, r₂, hdet⟩ := isBlockTraceMatrix_finThree21_entries rfl rfl h
  fin_cases r₁ <;> fin_cases r₂ <;> simp [h0] at hdet
/-- `B_{3,3}^α` (`α ≠ 0`) has `Δ`-trace `[O₂, E₁]`. -/
theorem deltaTrace_dim3B33Alg {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    deltaTrace F (dim3B33Alg F α) = [.O 2, .E 1] :=
  deltaTrace_finThree21_of_isBlockTraceMatrix (.inl rfl) (.inr rfl) (fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp) (by simp) (fun r ↦ by fin_cases r <;> simp)
    ⟨2, 1, by simp [hα]⟩
/-- `B_{3,3}^α` (`α ≠ 0`) has `δ`-index `[2, 1]`. -/
theorem deltaIndex_dim3B33Alg {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    deltaIndex F (dim3B33Alg F α) = [2, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3B33Alg hα]; rfl

/-- `B_{3,4}` satisfies `IsBlockTraceMatrix` for `[O₂, E₁]`. -/
theorem isBlockTraceMatrix_dim3B34Matrix {F : Type*} [Field F] (iRoot : F) :
    IsBlockTraceMatrix F iRoot [.O 2, .E 1] ((dim3B34Matrix F iRoot).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) :=
  isBlockTraceMatrix_finThree21_submatrix iRoot rfl rfl
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨2, 0, by simp⟩
/-- `B_{3,4}` has `Δ`-trace `[O₂, E₁]`. -/
theorem deltaTrace_dim3B34Alg {F : Type*} [Field F] (iRoot : F) :
    deltaTrace F (dim3B34Alg F iRoot) = [.O 2, .E 1] :=
  deltaTrace_finThree21_of_isBlockTraceMatrix (.inl rfl) (.inr rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨2, 0, by simp⟩
/-- `B_{3,4}` has `δ`-index `[2, 1]`. -/
theorem deltaIndex_dim3B34Alg {F : Type*} [Field F] (iRoot : F) :
    deltaIndex F (dim3B34Alg F iRoot) = [2, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3B34Alg]; rfl

/-- `B_{3,5}^{α, β}` satisfies `IsBlockTraceMatrix` for `[E₂, O₁]` iff `α ≠ 0 ∨ β ≠ 0`. -/
theorem isBlockTraceMatrix_dim3B35Matrix_iff {F : Type*} [Field F] (iRoot : F) (α β : F) :
    IsBlockTraceMatrix F iRoot [.E 2, .O 1] ((dim3B35Matrix F α β).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) ↔
      α ≠ 0 ∨ β ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hab ↦ isBlockTraceMatrix_finThree21_submatrix iRoot rfl rfl (fun i j ↦
    by fin_cases i <;> fin_cases j <;> simp) (by simp) (fun r ↦ by fin_cases r <;> simp)
    (hab.elim (fun hα ↦ ⟨0, 2, by simp [hα.symm]⟩) fun hβ ↦ ⟨0, 1, by simp [hβ]⟩)⟩
  obtain ⟨_, _, _, r₁, r₂, hdet⟩ := isBlockTraceMatrix_finThree21_entries rfl rfl h
  by_contra! h0; rcases h0 with ⟨rfl, rfl⟩; fin_cases r₁ <;> fin_cases r₂ <;> simp at hdet
/-- `B_{3,5}^{α, β}` (`α ≠ 0 ∨ β ≠ 0`) has `Δ`-trace `[E₂, O₁]`. -/
theorem deltaTrace_dim3B35Alg {F : Type*} [Field F] {α β : F} (h : α ≠ 0 ∨ β ≠ 0) :
    deltaTrace F (dim3B35Alg F α β) = [.E 2, .O 1] :=
  deltaTrace_finThree21_of_isBlockTraceMatrix (.inr rfl) (.inl rfl) (fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp) (by simp) (fun r ↦ by fin_cases r <;> simp)
    (h.elim (fun hα ↦ ⟨0, 2, by simp [hα.symm]⟩) fun hβ ↦ ⟨0, 1, by simp [hβ]⟩)
/-- `B_{3,5}^{α, β}` (`α ≠ 0 ∨ β ≠ 0`) has `δ`-index `[2, 1]`. -/
theorem deltaIndex_dim3B35Alg {F : Type*} [Field F] {α β : F} (h : α ≠ 0 ∨ β ≠ 0) :
    deltaIndex F (dim3B35Alg F α β) = [2, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3B35Alg h]; rfl

/-- `B_{3,6}^α` satisfies `IsBlockTraceMatrix` for `[E₂, O₁]`. -/
theorem isBlockTraceMatrix_dim3B36Matrix {F : Type*} [Field F] (iRoot : F) (α : F) :
    IsBlockTraceMatrix F iRoot [.E 2, .O 1] ((dim3B36Matrix F α).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) :=
  isBlockTraceMatrix_finThree21_submatrix iRoot rfl rfl
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨0, 1, by simp⟩
/-- `B_{3,6}^α` has `Δ`-trace `[E₂, O₁]`. -/
theorem deltaTrace_dim3B36Alg {F : Type*} [Field F] (α : F) :
    deltaTrace F (dim3B36Alg F α) = [.E 2, .O 1] :=
  deltaTrace_finThree21_of_isBlockTraceMatrix (.inr rfl) (.inl rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
    (fun r ↦ by fin_cases r <;> simp) ⟨0, 1, by simp⟩
/-- `B_{3,6}^α` has `δ`-index `[2, 1]`. -/
theorem deltaIndex_dim3B36Alg {F : Type*} [Field F] (α : F) :
    deltaIndex F (dim3B36Alg F α) = [2, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3B36Alg]; rfl

/-- `B_{3,7}^{α, β, γ}` satisfies `IsBlockTraceMatrix` for `[E₂, E₁]` iff `γ ≠ 0 ∨ α * β ≠ 1`. -/
theorem isBlockTraceMatrix_dim3B37Matrix_iff {F : Type*} [Field F] (iRoot : F) (α β γ : F) :
    IsBlockTraceMatrix F iRoot [.E 2, .E 1] ((dim3B37Matrix F α β γ).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) ↔
      γ ≠ 0 ∨ α * β ≠ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isBlockTraceMatrix_finThree21_submatrix iRoot rfl rfl (fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp) (by simp) (fun r ↦ by fin_cases r <;> simp)
    (h.elim (fun hγ ↦ ⟨0, 1, by simp [hγ]⟩) fun hab ↦ ⟨0, 2, by simpa using hab.symm⟩)⟩
  obtain ⟨_, _, _, r₁, r₂, hdet⟩ := isBlockTraceMatrix_finThree21_entries rfl rfl h
  by_contra! h0; rcases h0 with ⟨rfl, hab⟩; fin_cases r₁ <;> fin_cases r₂ <;> simp [hab] at hdet
/-- `B_{3,7}^{α, β, γ}` (`γ ≠ 0 ∨ α * β ≠ 1`) has `Δ`-trace `[E₂, E₁]`. -/
theorem deltaTrace_dim3B37Alg {F : Type*} [Field F] {α β γ : F} (h : γ ≠ 0 ∨ α * β ≠ 1) :
    deltaTrace F (dim3B37Alg F α β γ) = [.E 2, .E 1] :=
  deltaTrace_finThree21_of_isBlockTraceMatrix (.inr rfl) (.inr rfl) (fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp) (by simp) (fun r ↦ by fin_cases r <;> simp)
    (h.elim (fun hγ ↦ ⟨0, 1, by simp [hγ]⟩) fun hab ↦ ⟨0, 2, by simpa using hab.symm⟩)
/-- `B_{3,7}^{α, β, γ}` (`γ ≠ 0 ∨ α * β ≠ 1`) has `δ`-index `[2, 1]`. -/
theorem deltaIndex_dim3B37Alg {F : Type*} [Field F] {α β γ : F} (h : γ ≠ 0 ∨ α * β ≠ 1) :
    deltaIndex F (dim3B37Alg F α β γ) = [2, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3B37Alg h]; rfl

/-! ### 3. Block-diagonal symmetry group `G_D` and action formulas for `(2, 1)` blocks -/

private theorem two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h2 ↦ hchar <| neg_one_eq_one_iff.mp <|
  eq_of_sub_eq_zero (by rw [show (-1 : F) - 1 = -(2 : F) by ring, h2, neg_zero])

private theorem mem_blockDiagSubgroup_of_mem_traceGroup_21 {F : Type*} [Field F] {iRoot : F}
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {g : GL (BlockIdx [t₀, t₁]) F} (hg : g ∈ traceGroup F iRoot [t₀, t₁]) :
    g ∈ blockDiagSubgroup F iRoot [t₀, t₁] := by
  have hne : t₀ ≠ t₁ := fun h ↦ by rw [h] at h₀; omega
  rcases mem_traceGroup_iff.mp hg with ⟨d, hd, p, hp, rfl⟩
  rcases mem_blockPermSubgroup_iff.mp hp with ⟨σ, hσ, hpM⟩
  have hσ_id : σ = 1 := by
    ext k; have hk : σ k = 0 ∨ σ k = 1 := by generalize σ k = m; fin_cases m <;> simp
    match k with
    | ⟨0, _⟩ =>
      rcases hk with h0 | h1
      · exact congrArg Fin.val h0
      · exfalso; have h := hσ 0; rw [show σ 0 = 1 from h1] at h; exact hne h.symm
    | ⟨1, _⟩ =>
      rcases hk with h0 | h1
      · exfalso; have h := hσ 1; rw [show σ 1 = 0 from h0] at h; exact hne h
      · exact congrArg Fin.val h1
  have hpe : blockPermEquiv σ hσ = 1 := by
    subst hσ_id; exact Equiv.ext fun ⟨_, _⟩ ↦ Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl)
  rw [show p = 1 from Units.ext (by rw [hpM, hpe, Matrix.permMatrix_one, Units.val_one]), mul_one]
  exact hd

private theorem isBlockAutMatrix_O1 {F : Type*} [Field F] (iRoot : F) {x : F} (hx : x ≠ 0) :
    IsBlockAutMatrix F iRoot (.O 1) (Matrix.of fun _ _ ↦ x) := by
  refine (isBlockAutMatrix_O_iff iRoot (n := 1)).mpr ⟨x ^ 2, pow_ne_zero 2 hx, ?_⟩
  ext (i : Fin 1) (j : Fin 1); rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change ((Matrix.of fun _ _ ↦ x).transpose * (Matrix.of fun _ _ ↦ x) : Matrix (Fin 1) _ F) 0 0 =
    (x ^ 2 • (1 : Matrix (Fin 1) (Fin 1) F)) 0 0; simp [Matrix.mul_apply, sq]

private theorem isBlockAutMatrix_E1 {F : Type*} [Field F] (iRoot : F) :
    IsBlockAutMatrix F iRoot (.E 1) (Matrix.of fun _ _ ↦ (1 : F)) := by
  refine (isBlockAutMatrix_E_iff iRoot (n := 1)).mpr (isEAlgAutMatrix_iff.mpr
    ⟨fun i _ ↦ ⟨rfl, fun j hj ↦ (hj (Subsingleton.elim j i)).elim,
      fun k hk ↦ (hk (Subsingleton.elim k i)).elim⟩, ?_⟩)
  ext (i : Fin 1) (j : Fin 1); rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change ((Matrix.of fun _ _ ↦ (1 : F)).transpose * (Matrix.of fun _ _ ↦ (1 : F)) :
    Matrix (Fin 1) _ F) 0 0 = (1 : Matrix (Fin 1) (Fin 1) F) 0 0; simp [Matrix.mul_apply]

private theorem eq_one_of_isBlockAutMatrix_E1 {F : Type*} [Field F] {iRoot x : F}
    (h : IsBlockAutMatrix F iRoot (.E 1) (Matrix.of fun _ _ ↦ x)) : x = 1 :=
  (isEAlgAutMatrix_iff.mp ((isBlockAutMatrix_E_iff iRoot (n := 1)).mp h)).1 0 rfl |>.1

private theorem mul_transpose_eq_smul_one {F : Type*} [Field F] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) F} {lam : F} (hlam : lam ≠ 0) (hC : C.transpose * C = lam • 1) :
    C * C.transpose = lam • 1 := by
  have hinv : C⁻¹ = lam⁻¹ • C.transpose := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, hC, smul_smul, inv_mul_cancel₀ hlam, one_smul])
  have hR : C * (lam⁻¹ • C.transpose) = 1 := by
    rw [← hinv]; exact Matrix.mul_nonsing_inv C
      ((Matrix.isUnit_iff_isUnit_det C).mp (isUnit_of_transpose_mul_self_smul hlam hC))
  calc C * C.transpose = lam • (C * (lam⁻¹ • C.transpose)) := by
        rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul]
    _ = lam • 1 := by rw [hR]

private def block21DiagFun {F : Type*} {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2)
    (C : Matrix (Fin 2) (Fin 2) F) (x : F) :
    ∀ k : Fin ([t₀, t₁].length),
      Matrix (Fin ([t₀, t₁].get k).dim) (Fin ([t₀, t₁].get k).dim) F
  | ⟨0, _⟩ => Matrix.of fun i j ↦ C (Fin.cast h₀ i) (Fin.cast h₀ j)
  | ⟨1, _⟩ => Matrix.of fun _ _ ↦ x

private theorem block21DiagFun_mul_eq_one {F : Type*} [Field F] {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) {A B : Matrix (Fin 2) (Fin 2) F} (hAB : A * B = 1)
    {x y : F} (hxy : x * y = 1) :
    Matrix.blockDiagonal' (block21DiagFun (t₁ := t₁) h₀ A x) *
      Matrix.blockDiagonal' (block21DiagFun (t₁ := t₁) h₀ B y) = 1 := by
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  congr 1; funext k; match k with
  | ⟨0, _⟩ =>
    ext i j; rw [Matrix.mul_apply]
    change ∑ m : Fin t₀.dim, A (finCongr h₀ i) (finCongr h₀ m) *
      B (finCongr h₀ m) (finCongr h₀ j) = (1 : Matrix _ _ F) i j
    rw [Fintype.sum_equiv (finCongr h₀) _ (fun m ↦ A (finCongr h₀ i) m * B m (finCongr h₀ j))
      (fun _ ↦ rfl), ← Matrix.mul_apply, hAB]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | ⟨1, _⟩ =>
    ext i j; rw [fin_one_eq_zero h₁ i, fin_one_eq_zero h₁ j, Matrix.mul_apply,
      Fintype.sum_eq_single ⟨0, by simp [h₁]⟩]
    · simp [block21DiagFun, hxy]
    · intro r hr; exact (hr (fin_one_eq_zero h₁ r)).elim

private noncomputable def block21GL {F : Type*} [Field F] {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) {C : Matrix (Fin 2) (Fin 2) F} {lam : F} (hlam : lam ≠ 0)
    (hC : C.transpose * C = lam • 1) {x : F} (hx : x ≠ 0) : GL (BlockIdx [t₀, t₁]) F where
  val := Matrix.blockDiagonal' (block21DiagFun h₀ C x)
  inv := Matrix.blockDiagonal' (block21DiagFun h₀ (lam⁻¹ • C.transpose) x⁻¹)
  val_inv := block21DiagFun_mul_eq_one h₀ h₁ (by
    rw [Matrix.mul_smul, mul_transpose_eq_smul_one hlam hC, smul_smul, inv_mul_cancel₀ hlam,
      one_smul]) (mul_inv_cancel₀ hx)
  inv_val := block21DiagFun_mul_eq_one h₀ h₁ (by
    rw [Matrix.smul_mul, hC, smul_smul, inv_mul_cancel₀ hlam, one_smul]) (inv_mul_cancel₀ hx)

private theorem block21GL_mem_blockDiagSubgroup {F : Type*} [Field F] {iRoot : F}
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {C : Matrix (Fin 2) (Fin 2) F} {lam : F} (hlam : lam ≠ 0) (hC : C.transpose * C = lam • 1)
    {x : F} (hx : x ≠ 0)
    (hA₀ : IsBlockAutMatrix F iRoot t₀ (Matrix.of fun i j ↦ C (Fin.cast h₀ i) (Fin.cast h₀ j)))
    (hA₁ : IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x)) :
    block21GL h₀ h₁ hlam hC hx ∈ blockDiagSubgroup F iRoot [t₀, t₁] :=
  mem_blockDiagSubgroup_iff.mpr ⟨block21DiagFun h₀ C x, rfl, fun k ↦ by
    match k with | ⟨0, _⟩ => exact hA₀ | ⟨1, _⟩ => exact hA₁⟩

private theorem eq_block21GL_of_mem_blockDiagSubgroup {F : Type*} [Field F] {iRoot : F}
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {d : GL (BlockIdx [t₀, t₁]) F} (hd : d ∈ blockDiagSubgroup F iRoot [t₀, t₁]) :
    ∃ (C : Matrix (Fin 2) (Fin 2) F) (lam : F) (hlam : lam ≠ 0)
      (hC : C.transpose * C = lam • 1) (x : F) (hx : x ≠ 0),
      d = block21GL h₀ h₁ hlam hC hx ∧
      IsBlockAutMatrix F iRoot t₀ (Matrix.of fun i j ↦ C (Fin.cast h₀ i) (Fin.cast h₀ j)) ∧
      IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x) := by
  rcases mem_blockDiagSubgroup_iff.mp hd with ⟨D, hdM, hAut⟩
  let C : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ D 0 ((finCongr h₀).symm i)
    ((finCongr h₀).symm j)
  let x : F := D 1 ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩
  rcases (isBlockAutMatrix_iff.mp (hAut 0)).2 with ⟨lam, hlam, hD0⟩
  rcases (isBlockAutMatrix_iff.mp (hAut 1)).2 with ⟨μ, hμ, hD1⟩
  have hx : x ≠ 0 := by
    have h00 := congrArg (fun N ↦ N ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩) hD1
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨0, by simp [h₁]⟩] at h00
    · simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00
      exact fun h0 ↦ hμ (by rw [← h00, show D 1 ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩ = x from rfl,
        h0, zero_mul])
    · intro r hr; exact (hr (fin_one_eq_zero h₁ r)).elim
  have hC : C.transpose * C = lam • 1 := by
    let e₀ : Fin ([t₀, t₁].get 0).dim ≃ Fin 2 := finCongr (by simp [h₀])
    ext i j; rw [Matrix.mul_apply]
    have hD0ij := congrArg (fun N ↦ N (e₀.symm i) (e₀.symm j)) hD0
    rw [Matrix.mul_apply] at hD0ij
    have hsum : ∑ m : Fin 2, C.transpose i m * C m j =
        ∑ m : Fin ([t₀, t₁].get 0).dim, (D 0).transpose (e₀.symm i) m * D 0 m (e₀.symm j) :=
      Fintype.sum_equiv e₀.symm _ _ (fun _ ↦ rfl)
    rw [hsum, hD0ij]
    change lam • (1 : Matrix (Fin ([t₀, t₁].get 0).dim) _ F) (e₀.symm i) (e₀.symm j) =
      lam • (1 : Matrix (Fin 2) (Fin 2) F) i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne (e₀.symm.injective.ne hij), hij]
  have hD0_eq : D 0 = Matrix.of fun i j ↦ C (Fin.cast h₀ i) (Fin.cast h₀ j) := by
    ext i j; exact congrArg₂ (D 0) (Fin.ext rfl) (Fin.ext rfl)
  have hD1_eq : D 1 = Matrix.of fun _ _ ↦ x := by
    ext i j; rw [fin_one_eq_zero h₁ i, fin_one_eq_zero h₁ j]; rfl
  refine ⟨C, lam, hlam, hC, x, hx, Units.ext (hdM.trans ?_), hD0_eq ▸ hAut 0, hD1_eq ▸ hAut 1⟩
  congr 1; funext k; match k with | ⟨0, _⟩ => exact hD0_eq | ⟨1, _⟩ => exact hD1_eq

private theorem blockDiagonal'_block21_apply {F : Type*} [Zero F] {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) (C : Matrix (Fin 2) (Fin 2) F) (x : F) (i j : Fin 3) :
    (Matrix.blockDiagonal' (block21DiagFun (t₁ := t₁) h₀ C x) :
        Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)
      (blockIdxEquivFinThree21 h₀ h₁ i) (blockIdxEquivFinThree21 h₀ h₁ j) =
    if h : i.val < 2 then if h' : j.val < 2 then C ⟨i.val, h⟩ ⟨j.val, h'⟩ else 0
    else if j.val < 2 then 0 else x := by
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.blockDiagonal'_apply]; simp [block21DiagFun]) <;> rfl

private theorem traceAction_block21GL_entries {F : Type*} [Field F]
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {C : Matrix (Fin 2) (Fin 2) F} {lam : F} (hlam : lam ≠ 0) (hC : C.transpose * C = lam • 1)
    {x : F} (hx : x ≠ 0) {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (hrep : HasRepeatedBlockCols M) :
    traceAction (block21GL h₀ h₁ hlam hC hx) M
        (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2) =
      lam⁻¹ * x ^ 2 * (C 0 0 * M (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2)
        + C 1 0 * M (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2)) ∧
    traceAction (block21GL h₀ h₁ hlam hC hx) M
        (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2) =
      lam⁻¹ * x ^ 2 * (C 0 1 * M (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2)
        + C 1 1 * M (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2)) ∧
    traceAction (block21GL h₀ h₁ hlam hC hx) M
        (blockIdxEquivFinThree21 h₀ h₁ 2) (blockIdxEquivFinThree21 h₀ h₁ 0) =
      lam * x⁻¹ * M (blockIdxEquivFinThree21 h₀ h₁ 2) (blockIdxEquivFinThree21 h₀ h₁ 0) := by
  let e := blockIdxEquivFinThree21 h₀ h₁
  let g : GL (BlockIdx [t₀, t₁]) F := block21GL h₀ h₁ hlam hC hx
  have hgVal (i j : Fin 3) :
      (g : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F) (e i) (e j) =
        if h : i.val < 2 then if h' : j.val < 2 then C ⟨i.val, h⟩ ⟨j.val, h'⟩ else 0
        else if j.val < 2 then 0 else x := blockDiagonal'_block21_apply h₀ h₁ C x i j
  have hgInv (i j : Fin 3) :
      ((g⁻¹ : GL (BlockIdx [t₀, t₁]) F) : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)
          (e i) (e j) =
        if h : i.val < 2 then
          if h' : j.val < 2 then (lam⁻¹ • C.transpose) ⟨i.val, h⟩ ⟨j.val, h'⟩ else 0
        else if j.val < 2 then 0 else x⁻¹ :=
    blockDiagonal'_block21_apply h₀ h₁ (lam⁻¹ • C.transpose) x⁻¹ i j
  have hsum (f : BlockIdx [t₀, t₁] → F) :
      ∑ p : BlockIdx [t₀, t₁], f p = f (e 0) + f (e 1) + f (e 2) := by
    rw [Fintype.sum_equiv e.symm f (fun i ↦ f (e i)) (fun p ↦ by simp [e]), Fin.sum_univ_three]
  have hMhad2 (p : BlockIdx [t₀, t₁]) :
      (M * hadamardSq (g : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)) p (e 2) =
        M p (e 2) * x ^ 2 := by
    rw [Matrix.mul_apply, hsum]; simp only [hadamardSq_apply, hgVal]; dsimp; ring
  have hMhad0 (p : BlockIdx [t₀, t₁]) :
      (M * hadamardSq (g : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)) p (e 0) =
        M p (e 0) * lam := by
    rw [Matrix.mul_apply, hsum]
    have hcol : M p (e 1) = M p (e 0) :=
      (hasRepeatedBlockCols_iff.mp hrep) p 0 ⟨1, by simp [h₀]⟩ ⟨0, by simp [h₀]⟩
    have hsq : C 0 0 ^ 2 + C 1 0 ^ 2 = lam := by
      have h := congrArg (fun N ↦ N 0 0) hC; rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [Matrix.transpose_apply, sq] using h
    simp only [hadamardSq_apply, hgVal]; dsimp; rw [hcol]; linear_combination M p (e 0) * hsq
  have hact (i j : Fin 3) : traceAction g M (e i) (e j) =
      ((g⁻¹ : GL (BlockIdx [t₀, t₁]) F) : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)
          (e i) (e 0) *
        (M * hadamardSq (g : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)) (e 0) (e j) +
      ((g⁻¹ : GL (BlockIdx [t₀, t₁]) F) : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)
          (e i) (e 1) *
        (M * hadamardSq (g : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)) (e 1) (e j) +
      ((g⁻¹ : GL (BlockIdx [t₀, t₁]) F) : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)
          (e i) (e 2) *
        (M * hadamardSq (g : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F)) (e 2) (e j) := by
    rw [traceAction_eq_gl_inv, Matrix.mul_assoc, Matrix.mul_apply, hsum]
  refine ⟨?_, ?_, ?_⟩
  · rw [show traceAction g M (e 0) (e 2) = _ from hact 0 2]
    simp only [hMhad2, hgInv, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; dsimp; ring
  · rw [show traceAction g M (e 1) (e 2) = _ from hact 1 2]
    simp only [hMhad2, hgInv, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; dsimp; ring
  · rw [show traceAction g M (e 2) (e 0) = _ from hact 2 0]
    simp only [hMhad0, hgInv, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; dsimp; ring

private theorem traceAction_block21GL_sq_add_sq {F : Type*} [Field F]
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {C : Matrix (Fin 2) (Fin 2) F} {lam : F} (hlam : lam ≠ 0) (hC : C.transpose * C = lam • 1)
    {x : F} (hx : x ≠ 0) {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (hrep : HasRepeatedBlockCols M) :
    traceAction (block21GL h₀ h₁ hlam hC hx) M
        (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2) ^ 2 +
      traceAction (block21GL h₀ h₁ hlam hC hx) M
        (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2) ^ 2 =
      lam⁻¹ * x ^ 4 * (M (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2) ^ 2 +
        M (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2) ^ 2) := by
  obtain ⟨h02, h12, _⟩ := traceAction_block21GL_entries h₀ h₁ hlam hC hx hrep
  have hCCt := mul_transpose_eq_smul_one hlam hC
  have h00 : C 0 0 ^ 2 + C 0 1 ^ 2 = lam := by
    have h := congrArg (fun N ↦ N 0 0) hCCt; rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    simpa [Matrix.transpose_apply, sq] using h
  have h11 : C 1 0 ^ 2 + C 1 1 ^ 2 = lam := by
    have h := congrArg (fun N ↦ N 1 1) hCCt; rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    simpa [Matrix.transpose_apply, sq] using h
  have h01 : C 0 0 * C 1 0 + C 0 1 * C 1 1 = 0 := by
    have h := congrArg (fun N ↦ N 0 1) hCCt; rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    simpa [Matrix.transpose_apply] using h
  set a := M (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2)
  set b := M (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2)
  rw [h02, h12]
  have hin : (C 0 0 * a + C 1 0 * b) ^ 2 + (C 0 1 * a + C 1 1 * b) ^ 2 = lam * (a ^ 2 + b ^ 2) := by
    linear_combination a ^ 2 * h00 + b ^ 2 * h11 + 2 * a * b * h01
  calc (lam⁻¹ * x ^ 2 * (C 0 0 * a + C 1 0 * b)) ^ 2 +
        (lam⁻¹ * x ^ 2 * (C 0 1 * a + C 1 1 * b)) ^ 2
      = (lam⁻¹ * x ^ 2) ^ 2 * ((C 0 0 * a + C 1 0 * b) ^ 2 + (C 0 1 * a + C 1 1 * b) ^ 2) := by ring
    _ = (lam⁻¹ * x ^ 2) ^ 2 * (lam * (a ^ 2 + b ^ 2)) := by rw [hin]
    _ = lam⁻¹ * x ^ 4 * (a ^ 2 + b ^ 2) := by field_simp [hlam]

private theorem ext_isBlockTraceMatrix_finThree21 {F : Type*} [Field F] {iRoot : F}
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {M N : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁] M) (hN : IsBlockTraceMatrix F iRoot [t₀, t₁] N)
    (h02 : M (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2) =
      N (blockIdxEquivFinThree21 h₀ h₁ 0) (blockIdxEquivFinThree21 h₀ h₁ 2))
    (h12 : M (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2) =
      N (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2))
    (h20 : M (blockIdxEquivFinThree21 h₀ h₁ 2) (blockIdxEquivFinThree21 h₀ h₁ 0) =
      N (blockIdxEquivFinThree21 h₀ h₁ 2) (blockIdxEquivFinThree21 h₀ h₁ 0)) : M = N := by
  obtain ⟨hMd0, hMd1, hMrep, _⟩ := isBlockTraceMatrix_finThree21_entries h₀ h₁ hM
  obtain ⟨hNd0, hNd1, hNrep, _⟩ := isBlockTraceMatrix_finThree21_entries h₀ h₁ hN
  refine ext_blockIdx_finThree21 h₀ h₁ fun i j ↦ ?_
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact (hMd0 0 0).trans (hNd0 0 0).symm
  | ⟨0, _⟩, ⟨1, _⟩ => exact (hMd0 0 1).trans (hNd0 0 1).symm
  | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨1, _⟩, ⟨0, _⟩ => exact (hMd0 1 0).trans (hNd0 1 0).symm
  | ⟨1, _⟩, ⟨1, _⟩ => exact (hMd0 1 1).trans (hNd0 1 1).symm
  | ⟨1, _⟩, ⟨2, _⟩ => exact h12
  | ⟨2, _⟩, ⟨0, _⟩ => exact h20
  | ⟨2, _⟩, ⟨1, _⟩ =>
    change M (blockIdxEquivFinThree21 h₀ h₁ 2) (blockIdxEquivFinThree21 h₀ h₁ 1) =
      N (blockIdxEquivFinThree21 h₀ h₁ 2) (blockIdxEquivFinThree21 h₀ h₁ 1)
    rw [← hMrep 2, ← hNrep 2]; exact h20
  | ⟨2, _⟩, ⟨2, _⟩ => exact hMd1.trans hNd1.symm

private theorem traceAction_block21GL_eq_submatrix {F : Type*} [Field F] {iRoot : F}
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {C : Matrix (Fin 2) (Fin 2) F} {lam : F} (hlam : lam ≠ 0) (hC : C.transpose * C = lam • 1)
    {x : F} (hx : x ≠ 0)
    (hA₀ : IsBlockAutMatrix F iRoot t₀ (Matrix.of fun i j ↦ C (Fin.cast h₀ i) (Fin.cast h₀ j)))
    (hA₁ : IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x))
    {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁] M) {N : Matrix (Fin 3) (Fin 3) F}
    (hN : IsBlockTraceMatrix F iRoot [t₀, t₁]
      (N.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm (blockIdxEquivFinThree21 h₀ h₁).symm))
    (h02 : lam⁻¹ * x ^ 2 * (C 0 0 * M (blockIdxEquivFinThree21 h₀ h₁ 0)
        (blockIdxEquivFinThree21 h₀ h₁ 2) +
      C 1 0 * M (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2)) = N 0 2)
    (h12 : lam⁻¹ * x ^ 2 * (C 0 1 * M (blockIdxEquivFinThree21 h₀ h₁ 0)
        (blockIdxEquivFinThree21 h₀ h₁ 2) +
      C 1 1 * M (blockIdxEquivFinThree21 h₀ h₁ 1) (blockIdxEquivFinThree21 h₀ h₁ 2)) = N 1 2)
    (h20 : lam * x⁻¹ * M (blockIdxEquivFinThree21 h₀ h₁ 2) (blockIdxEquivFinThree21 h₀ h₁ 0) =
      N 2 0) :
    ∃ g ∈ traceGroup F iRoot [t₀, t₁], traceAction g M =
      N.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm (blockIdxEquivFinThree21 h₀ h₁).symm := by
  let g := block21GL h₀ h₁ hlam hC hx
  have hg : g ∈ traceGroup F iRoot [t₀, t₁] := blockDiagSubgroup_le_traceGroup F iRoot _
    (block21GL_mem_blockDiagSubgroup h₀ h₁ hlam hC hx hA₀ hA₁)
  obtain ⟨e02, e12, e20⟩ := traceAction_block21GL_entries h₀ h₁ hlam hC hx
    (isBlockTraceMatrix_iff.mp hM).2.1
  exact ⟨g, hg, ext_isBlockTraceMatrix_finThree21 h₀ h₁ (traceAction_mem_isBlockTraceMatrix hM hg)
    hN (by rw [e02, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h02])
    (by rw [e12, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h12])
    (by rw [e20, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h20])⟩

private theorem algEquiv_submatrix21_of_traceAction {F : Type*} [Field F] {iRoot : F}
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1)
    {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F} {N : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁] M) {g : GL (BlockIdx [t₀, t₁]) F}
    (hg : g ∈ traceGroup F iRoot [t₀, t₁]) (hact : traceAction g M =
      N.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm (blockIdxEquivFinThree21 h₀ h₁).symm) :
    Nonempty (colOfMatrix M ≃ₙₐ[F] colOfMatrix N) :=
  ⟨(colOfMatrixEquivOfTraceAction (isBlockTraceMatrix_iff.mp hM).2.1 hg).symm.trans
    (hact ▸ colOfMatrixSubmatrixEquiv (blockIdxEquivFinThree21 h₀ h₁).symm N)⟩

private theorem nonempty_algEquiv_submatrix21_iff {F : Type*} [Field F]
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 2) (h₁ : t₁.dim = 1) (hv₀ : t₀.IsValid)
    (hv₁ : t₁.IsValid) {iRoot : F} (hi : iRoot ^ 2 = -1) {M M' : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁]
      (M.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm (blockIdxEquivFinThree21 h₀ h₁).symm))
    (hM' : IsBlockTraceMatrix F iRoot [t₀, t₁]
      (M'.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm (blockIdxEquivFinThree21 h₀ h₁).symm)) :
    Nonempty (colOfMatrix M ≃ₙₐ[F] colOfMatrix M') ↔ ∃ g ∈ traceGroup F iRoot [t₀, t₁],
      traceAction g (M.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm
        (blockIdxEquivFinThree21 h₀ h₁).symm) = M'.submatrix (blockIdxEquivFinThree21 h₀ h₁).symm
          (blockIdxEquivFinThree21 h₀ h₁).symm := by
  let e := (blockIdxEquivFinThree21 h₀ h₁).symm
  rw [← equiv_colOfMatrix_iff_exists_traceGroup hi (fun _ ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption) hM hM']
  exact ⟨fun ⟨φ⟩ ↦ ⟨(colOfMatrixSubmatrixEquiv e _).trans
      (φ.trans (colOfMatrixSubmatrixEquiv e _).symm)⟩,
    fun ⟨ψ⟩ ↦ ⟨(colOfMatrixSubmatrixEquiv e _).symm.trans
      (ψ.trans (colOfMatrixSubmatrixEquiv e _))⟩⟩

/-! ### 4. Orbit reductions for `(O₂, O₁)`, `(O₂, E₁)`, `(E₂, O₁)`, and `(E₂, E₁)` -/

private theorem ne_zero_of_isBlockTraceMatrix_O2 {F : Type*} [Field F] {iRoot : F}
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    {M : Matrix (BlockIdx [.O 2, t₁]) (BlockIdx [.O 2, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 2, t₁] M) :
    M (blockIdxEquivFinThree21 rfl h₁ 2) (blockIdxEquivFinThree21 rfl h₁ 0) ≠ 0 ∧
      (M (blockIdxEquivFinThree21 rfl h₁ 0) (blockIdxEquivFinThree21 rfl h₁ 2) ≠ 0 ∨
        M (blockIdxEquivFinThree21 rfl h₁ 1) (blockIdxEquivFinThree21 rfl h₁ 2) ≠ 0) := by
  let e := blockIdxEquivFinThree21 (t₀ := .O 2) rfl h₁
  obtain ⟨hMd0, _, _, r₁, r₂, hdet⟩ := isBlockTraceMatrix_finThree21_entries rfl h₁ hM
  have h00 : M (e 0) (e 0) = 0 := (hMd0 0 0).trans (by simp)
  have h10 : M (e 1) (e 0) = 0 := (hMd0 1 0).trans (by simp)
  refine ⟨fun h20 ↦ hdet ?_, ?_⟩
  · have hcol (r : Fin 3) : M (e r) (e 0) = 0 := by fin_cases r <;> assumption
    rw [hcol r₁, hcol r₂]; ring
  · by_contra! h0; rcases h0 with ⟨h02, h12⟩
    have hzero (r : Fin 3) : r ≠ 2 → M (e r) (e 0) = 0 ∧ M (e r) (e 2) = 0 := fun hr ↦ by
      fin_cases r <;> [exact ⟨h00, h02⟩; exact ⟨h10, h12⟩; exact (hr rfl).elim]
    apply hdet
    by_cases h1 : r₁ = 2 <;> by_cases h2 : r₂ = 2
    · subst h1 h2; rfl
    · rw [(hzero r₂ h2).1, (hzero r₂ h2).2]; ring
    · rw [(hzero r₁ h1).1, (hzero r₁ h1).2]; ring
    · rw [(hzero r₁ h1).1, (hzero r₂ h2).1]; ring

private theorem exists_block21GL_isotropic_O2 {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    (hA₁ : IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ (1 : F)))
    {M : Matrix (BlockIdx [.O 2, t₁]) (BlockIdx [.O 2, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 2, t₁] M)
    (hiso : M (blockIdxEquivFinThree21 rfl h₁ 0) (blockIdxEquivFinThree21 rfl h₁ 2) ^ 2 +
      M (blockIdxEquivFinThree21 rfl h₁ 1) (blockIdxEquivFinThree21 rfl h₁ 2) ^ 2 = 0)
    {N : Matrix (Fin 3) (Fin 3) F}
    (hN : IsBlockTraceMatrix F iRoot [.O 2, t₁]
      (N.submatrix (blockIdxEquivFinThree21 rfl h₁).symm (blockIdxEquivFinThree21 rfl h₁).symm))
    (hN02 : N 0 2 = 1) (hN12 : N 1 2 = iRoot) (hN20 : N 2 0 = 1) :
    ∃ g ∈ traceGroup F iRoot [.O 2, t₁], traceAction g M =
      N.submatrix (blockIdxEquivFinThree21 rfl h₁).symm (blockIdxEquivFinThree21 rfl h₁).symm := by
  classical
  set a₁₃ := M (blockIdxEquivFinThree21 rfl h₁ 0) (blockIdxEquivFinThree21 rfl h₁ 2)
  set a₂₃ := M (blockIdxEquivFinThree21 rfl h₁ 1) (blockIdxEquivFinThree21 rfl h₁ 2)
  set a₃₁ := M (blockIdxEquivFinThree21 rfl h₁ 2) (blockIdxEquivFinThree21 rfl h₁ 0)
  obtain ⟨ha₃₁, ha₁₃_or_a₂₃⟩ := ne_zero_of_isBlockTraceMatrix_O2 h₁ hM
  have ha₁₃ : a₁₃ ≠ 0 := fun h0 ↦ ha₁₃_or_a₂₃.elim (fun h ↦ h h0)
    (fun h ↦ h (sq_eq_zero_iff.mp (by simpa [h0] using hiso)))
  have hfac : (a₂₃ - iRoot * a₁₃) * (a₂₃ + iRoot * a₁₃) = 0 := by
    linear_combination hiso - a₁₃ ^ 2 * hi
  let ε : F := if a₂₃ = iRoot * a₁₃ then 1 else -1
  have hε2 : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> ring
  have ha₂₃ : a₂₃ = ε * iRoot * a₁₃ := by
    rcases mul_eq_zero.mp hfac with h | h
    · simp [ε, sub_eq_zero.mp h]
    · have h' : a₂₃ = -(iRoot * a₁₃) := eq_neg_of_add_eq_zero_left h
      dsimp [ε]; split_ifs with h1 <;> [rw [one_mul, h1]; (rw [h']; ring)]
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let u : F := (a₁₃ * a₃₁)⁻¹; let w : F := a₁₃
  let p : F := (u + w) / 2; let q : F := -iRoot * (u - w) / 2
  let C : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then p else -q) else (if j = 0 then ε * q else ε * p)
  have hlam_eq : p ^ 2 + q ^ 2 = a₃₁⁻¹ := by
    have h1 : p ^ 2 + q ^ 2 = u * w := by
      dsimp [p, q]; field_simp [h2]; linear_combination (u - w) ^ 2 * hi
    rw [h1]; dsimp [u, w]; field_simp [ha₁₃, ha₃₁]
  have hC : C.transpose * C = a₃₁⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [C]
    · linear_combination hlam_eq + q ^ 2 * hε2
    · linear_combination p * q * hε2
    · linear_combination p * q * hε2
    · linear_combination hlam_eq + p ^ 2 * hε2
  have ha₃₁' : a₃₁ ≠ 0 := ha₃₁
  refine traceAction_block21GL_eq_submatrix rfl h₁ (inv_ne_zero ha₃₁') hC one_ne_zero
    ((isBlockAutMatrix_O_iff iRoot (n := 2)).mpr ⟨a₃₁⁻¹, inv_ne_zero ha₃₁', hC⟩) hA₁ hM hN ?_ ?_ ?_
  · rw [hN02]; change (a₃₁⁻¹)⁻¹ * (1 : F) ^ 2 * (p * a₁₃ + ε * q * a₂₃) = 1
    rw [ha₂₃, show p * a₁₃ + ε * q * (ε * iRoot * a₁₃) = a₁₃ * (p + iRoot * q) by
      linear_combination q * iRoot * a₁₃ * hε2, show p + iRoot * q = u by
      dsimp [p, q]; field_simp [h2]; linear_combination -(u - w) * hi]
    dsimp [u]; field_simp [ha₁₃, ha₃₁']
  · rw [hN12]; change (a₃₁⁻¹)⁻¹ * (1 : F) ^ 2 * (-q * a₁₃ + ε * p * a₂₃) = iRoot
    rw [ha₂₃, show -q * a₁₃ + ε * p * (ε * iRoot * a₁₃) = a₁₃ * (-q + iRoot * p) by
      linear_combination p * iRoot * a₁₃ * hε2, show -q + iRoot * p = iRoot * u by
      dsimp [p, q]; field_simp [h2]; ring]
    dsimp [u]; field_simp [ha₁₃, ha₃₁']
  · rw [hN20]; change a₃₁⁻¹ * (1 : F)⁻¹ * a₃₁ = 1; field_simp [ha₃₁']

/-- Subcase `(O₂, O₁)`: every matrix in `E(O₂, O₁)` lies in the `G(O₂, O₁)`-orbit of `B_{3,1}` or
`B_{3,2}`. -/
theorem exists_traceGroup_dim3B31_or_dim3B32_of_isBlockTraceMatrix {F : Type*} [Field F]
    [IsAlgClosed F] (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    {M : Matrix (BlockIdx [.O 2, .O 1]) (BlockIdx [.O 2, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 2, .O 1] M) :
    (∃ g ∈ traceGroup F iRoot [.O 2, .O 1], traceAction g M = (dim3B31Matrix F).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) ∨
    (∃ g ∈ traceGroup F iRoot [.O 2, .O 1], traceAction g M = (dim3B32Matrix F iRoot).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) := by
  set a₁₃ := M (blockIdxEquivFinThree21 rfl rfl 0) (blockIdxEquivFinThree21 rfl rfl 2)
  set a₂₃ := M (blockIdxEquivFinThree21 rfl rfl 1) (blockIdxEquivFinThree21 rfl rfl 2)
  set a₃₁ := M (blockIdxEquivFinThree21 rfl rfl 2) (blockIdxEquivFinThree21 rfl rfl 0)
  by_cases hs : a₁₃ ^ 2 + a₂₃ ^ 2 = 0
  · exact Or.inr (exists_block21GL_isotropic_O2 hchar hi rfl (isBlockAutMatrix_O1 iRoot one_ne_zero)
      hM hs (isBlockTraceMatrix_dim3B32Matrix iRoot) (by simp) (by simp) (by simp))
  · left
    have ha₃₁ : a₃₁ ≠ 0 := (ne_zero_of_isBlockTraceMatrix_O2 rfl hM).1
    set s := a₁₃ ^ 2 + a₂₃ ^ 2
    obtain ⟨x, hx_root⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 3 - Polynomial.C (s * a₃₁)⁻¹ : Polynomial F)
      (by rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 3)]; decide)
    have hx_cube : x ^ 3 = (s * a₃₁)⁻¹ :=
      sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hx_root)
    have hx : x ≠ 0 := fun h0 ↦ inv_ne_zero (mul_ne_zero hs ha₃₁) (by rw [← hx_cube, h0]; ring)
    let t : F := x ^ 2; let lam : F := t ^ 2 * s
    have hlam : lam ≠ 0 := mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 hx)) hs
    let C : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -(t * a₂₃) else t * a₁₃)
      else (if j = 0 then t * a₁₃ else t * a₂₃)
    have hC : C.transpose * C = lam • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> (simp [C, lam, s]; ring)
    refine traceAction_block21GL_eq_submatrix rfl rfl hlam hC hx
      ((isBlockAutMatrix_O_iff iRoot (n := 2)).mpr ⟨lam, hlam, hC⟩)
      (isBlockAutMatrix_O1 iRoot hx) hM (isBlockTraceMatrix_dim3B31Matrix iRoot) ?_ ?_ ?_
    · change lam⁻¹ * x ^ 2 * (-(t * a₂₃) * a₁₃ + t * a₁₃ * a₂₃) = 0; ring
    · change lam⁻¹ * x ^ 2 * (t * a₁₃ * a₁₃ + t * a₂₃ * a₂₃) = 1
      rw [show t * a₁₃ * a₁₃ + t * a₂₃ * a₂₃ = t * s by dsimp [s]; ring]
      dsimp [lam, t]; field_simp [hx, hs]
    · change lam * x⁻¹ * a₃₁ = 1
      rw [show lam * x⁻¹ * a₃₁ = x ^ 3 * (s * a₃₁) by dsimp [lam, t]; field_simp [hx], hx_cube,
        inv_mul_cancel₀ (mul_ne_zero hs ha₃₁)]

/-- Subcase `(O₂, O₁)`: every block-canonical matrix in `E(O₂, O₁)` gives an algebra isomorphic to
`B_{3,1}` or `B_{3,2}`. -/
theorem nonempty_algEquiv_dim3B31_or_dim3B32_of_isBlockTraceMatrix {F : Type*} [Field F]
    [IsAlgClosed F] (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    {M : Matrix (BlockIdx [.O 2, .O 1]) (BlockIdx [.O 2, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 2, .O 1] M) :
    Nonempty (colOfMatrix M ≃ₙₐ[F] dim3B31Alg F) ∨
      Nonempty (colOfMatrix M ≃ₙₐ[F] dim3B32Alg F iRoot) :=
  (exists_traceGroup_dim3B31_or_dim3B32_of_isBlockTraceMatrix hchar hi hM).imp
    (fun ⟨_, hg, hact⟩ ↦ algEquiv_submatrix21_of_traceAction rfl rfl hM hg hact)
    (fun ⟨_, hg, hact⟩ ↦ algEquiv_submatrix21_of_traceAction rfl rfl hM hg hact)

/-- Subcase `(O₂, E₁)`: every matrix in `E(O₂, E₁)` lies in the `G(O₂, E₁)`-orbit of `B_{3,3}^α`
(`α ≠ 0`) or `B_{3,4}`. -/
theorem exists_traceGroup_dim3B33_or_dim3B34_of_isBlockTraceMatrix {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    {M : Matrix (BlockIdx [.O 2, .E 1]) (BlockIdx [.O 2, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 2, .E 1] M) :
    (∃ (α : F) (g : GL (BlockIdx [.O 2, .E 1]) F), α ≠ 0 ∧ g ∈ traceGroup F iRoot [.O 2, .E 1] ∧
      traceAction g M = (dim3B33Matrix F α).submatrix
        (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) ∨
    (∃ g ∈ traceGroup F iRoot [.O 2, .E 1], traceAction g M = (dim3B34Matrix F iRoot).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) := by
  set a₁₃ := M (blockIdxEquivFinThree21 rfl rfl 0) (blockIdxEquivFinThree21 rfl rfl 2)
  set a₂₃ := M (blockIdxEquivFinThree21 rfl rfl 1) (blockIdxEquivFinThree21 rfl rfl 2)
  set a₃₁ := M (blockIdxEquivFinThree21 rfl rfl 2) (blockIdxEquivFinThree21 rfl rfl 0)
  by_cases hs : a₁₃ ^ 2 + a₂₃ ^ 2 = 0
  · exact Or.inr (exists_block21GL_isotropic_O2 hchar hi rfl (isBlockAutMatrix_E1 iRoot) hM hs
      (isBlockTraceMatrix_dim3B34Matrix iRoot) (by simp) (by simp) (by simp))
  · left
    have ha₃₁ : a₃₁ ≠ 0 := (ne_zero_of_isBlockTraceMatrix_O2 rfl hM).1
    set s := a₁₃ ^ 2 + a₂₃ ^ 2; let α : F := s * a₃₁; have hα : α ≠ 0 := mul_ne_zero hs ha₃₁
    let C : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -a₂₃ else a₁₃) else (if j = 0 then a₁₃ else a₂₃)
    have hC : C.transpose * C = s • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> (simp [C, s]; ring)
    obtain ⟨g, hg, hact⟩ := traceAction_block21GL_eq_submatrix rfl rfl hs hC one_ne_zero
      ((isBlockAutMatrix_O_iff iRoot (n := 2)).mpr ⟨s, hs, hC⟩) (isBlockAutMatrix_E1 iRoot) hM
      ((isBlockTraceMatrix_dim3B33Matrix_iff iRoot α).mpr hα)
      (by change s⁻¹ * (1 : F) ^ 2 * (-a₂₃ * a₁₃ + a₁₃ * a₂₃) = 0; ring)
      (by change s⁻¹ * (1 : F) ^ 2 * (a₁₃ * a₁₃ + a₂₃ * a₂₃) = 1
          rw [show a₁₃ * a₁₃ + a₂₃ * a₂₃ = s by dsimp [s]; ring]; field_simp [hs])
      (by change s * (1 : F)⁻¹ * a₃₁ = α; simp [α])
    exact ⟨α, g, hα, hg, hact⟩

/-- Subcase `(O₂, E₁)`: every block-canonical matrix in `E(O₂, E₁)` gives an algebra isomorphic to
`B_{3,3}^α` (`α ≠ 0`) or `B_{3,4}`. -/
theorem nonempty_algEquiv_dim3B33_or_dim3B34_of_isBlockTraceMatrix {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    {M : Matrix (BlockIdx [.O 2, .E 1]) (BlockIdx [.O 2, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 2, .E 1] M) :
    (∃ α : F, α ≠ 0 ∧ Nonempty (colOfMatrix M ≃ₙₐ[F] dim3B33Alg F α)) ∨
      Nonempty (colOfMatrix M ≃ₙₐ[F] dim3B34Alg F iRoot) :=
  (exists_traceGroup_dim3B33_or_dim3B34_of_isBlockTraceMatrix hchar hi hM).imp
    (fun ⟨α, _, hα, hg, hact⟩ ↦ ⟨α, hα, algEquiv_submatrix21_of_traceAction rfl rfl hM hg hact⟩)
    (fun ⟨_, hg, hact⟩ ↦ algEquiv_submatrix21_of_traceAction rfl rfl hM hg hact)

private def e2AutMat (F : Type*) [Zero F] [One F] (ε : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then ε else 0

private theorem e2AutMat_transpose_mul {F : Type*} [Field F] {ε : F} (hε : ε = 1 ∨ ε = -1) :
    (e2AutMat F ε).transpose * e2AutMat F ε = (1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e2AutMat, hε2]

private theorem isBlockAutMatrix_E2_e2AutMat {F : Type*} [Field F] (iRoot : F) {ε : F}
    (hε : ε = 1 ∨ ε = -1) : IsBlockAutMatrix F iRoot (.E 2) (e2AutMat F ε) :=
  (isBlockAutMatrix_E_iff iRoot (n := 2)).mpr ((isEAlgAutMatrix_two_iff _).mpr ⟨ε, hε, rfl⟩)

/-- Subcase `(E₂, O₁)`: every matrix in `E(E₂, O₁)` lies in the `G(E₂, O₁)`-orbit of
`B_{3,5}^{α, β}` (`α ≠ 0 ∨ β ≠ 0`) or `B_{3,6}^α`. -/
theorem exists_traceGroup_dim3B35_or_dim3B36_of_isBlockTraceMatrix {F : Type*} [Field F]
    [IsAlgClosed F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 2, .O 1]) (BlockIdx [.E 2, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 2, .O 1] M) :
    (∃ (α β : F) (g : GL (BlockIdx [.E 2, .O 1]) F), (α ≠ 0 ∨ β ≠ 0) ∧
      g ∈ traceGroup F iRoot [.E 2, .O 1] ∧ traceAction g M = (dim3B35Matrix F α β).submatrix
        (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) ∨
    (∃ (α : F) (g : GL (BlockIdx [.E 2, .O 1]) F), g ∈ traceGroup F iRoot [.E 2, .O 1] ∧
      traceAction g M = (dim3B36Matrix F α).submatrix
        (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) := by
  let e := blockIdxEquivFinThree21 (t₀ := .E 2) (t₁ := .O 1) rfl rfl
  set a₁₃ := M (e 0) (e 2); set a₂₃ := M (e 1) (e 2); set a₃₁ := M (e 2) (e 0)
  obtain ⟨hMd0, hMd1, _, r₁, r₂, hdet⟩ := isBlockTraceMatrix_finThree21_entries rfl rfl hM
  have h00 : M (e 0) (e 0) = 1 := (hMd0 0 0).trans (by simp)
  have h10 : M (e 1) (e 0) = 0 := (hMd0 1 0).trans (by simp)
  have h22 : M (e 2) (e 2) = 0 := hMd1.trans (by simp)
  have hC1 := e2AutMat_transpose_mul (F := F) (Or.inl rfl)
  by_cases ha₃₁ : a₃₁ = 0
  · right
    have ha₂₃ : a₂₃ ≠ 0 := fun h0 ↦ hdet (by
      have hprop (r : Fin 3) : M (e r) (e 2) = a₁₃ * M (e r) (e 0) := by
        fin_cases r <;> simp [h00, h10, h22, show M (e 2) (e 0) = 0 from ha₃₁,
          show M (e 1) (e 2) = 0 from h0, a₁₃]
      rw [hprop r₁, hprop r₂]; ring)
    obtain ⟨x, hx_sq⟩ := IsAlgClosed.isSquare a₂₃⁻¹
    have hx : x ≠ 0 := fun h0 ↦ inv_ne_zero ha₂₃ (by rw [hx_sq, h0, mul_zero])
    let α : F := a₁₃ * x ^ 2
    obtain ⟨g, hg, hact⟩ := traceAction_block21GL_eq_submatrix rfl rfl one_ne_zero hC1 hx
      (isBlockAutMatrix_E2_e2AutMat iRoot (Or.inl rfl)) (isBlockAutMatrix_O1 iRoot hx) hM
      (isBlockTraceMatrix_dim3B36Matrix iRoot α) (by simp [e2AutMat, α, a₁₃]; ring)
      (by change (1 : F)⁻¹ * x ^ 2 * (0 * a₁₃ + 1 * a₂₃) = 1
          simp only [inv_one, one_mul, zero_mul, zero_add, sq, ← hx_sq]; exact inv_mul_cancel₀ ha₂₃)
      (by change (1 : F) * x⁻¹ * a₃₁ = 0; rw [ha₃₁, mul_zero])
    exact ⟨α, g, hg, hact⟩
  · left
    have h12_ne : a₁₃ ≠ 0 ∨ a₂₃ ≠ 0 := by
      by_contra! h0; rcases h0 with ⟨h1, h2⟩
      have hcol (r : Fin 3) : M (e r) (e 2) = 0 := by
        fin_cases r <;> [exact h1; exact h2; exact h22]
      exact hdet (by rw [hcol r₁, hcol r₂]; ring)
    let α : F := a₁₃ * a₃₁ ^ 2; let β : F := a₂₃ * a₃₁ ^ 2
    have hab : α ≠ 0 ∨ β ≠ 0 := h12_ne.imp (fun h ↦ mul_ne_zero h (pow_ne_zero 2 ha₃₁))
      (fun h ↦ mul_ne_zero h (pow_ne_zero 2 ha₃₁))
    obtain ⟨g, hg, hact⟩ := traceAction_block21GL_eq_submatrix rfl rfl one_ne_zero hC1 ha₃₁
      (isBlockAutMatrix_E2_e2AutMat iRoot (Or.inl rfl)) (isBlockAutMatrix_O1 iRoot ha₃₁) hM
      ((isBlockTraceMatrix_dim3B35Matrix_iff iRoot α β).mpr hab) (by simp [e2AutMat, α, a₁₃]; ring)
      (by simp [e2AutMat, β, a₂₃]; ring)
      (by change (1 : F) * a₃₁⁻¹ * a₃₁ = 1; rw [one_mul, inv_mul_cancel₀ ha₃₁])
    exact ⟨α, β, g, hab, hg, hact⟩

/-- Subcase `(E₂, O₁)`: every block-canonical matrix in `E(E₂, O₁)` gives an algebra isomorphic to
`B_{3,5}^{α, β}` (`α ≠ 0 ∨ β ≠ 0`) or `B_{3,6}^α`. -/
theorem nonempty_algEquiv_dim3B35_or_dim3B36_of_isBlockTraceMatrix {F : Type*} [Field F]
    [IsAlgClosed F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 2, .O 1]) (BlockIdx [.E 2, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 2, .O 1] M) :
    (∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧ Nonempty (colOfMatrix M ≃ₙₐ[F] dim3B35Alg F α β)) ∨
      (∃ α : F, Nonempty (colOfMatrix M ≃ₙₐ[F] dim3B36Alg F α)) :=
  (exists_traceGroup_dim3B35_or_dim3B36_of_isBlockTraceMatrix hM).imp
    (fun ⟨α, β, _, hab, hg, hact⟩ ↦
      ⟨α, β, hab, algEquiv_submatrix21_of_traceAction rfl rfl hM hg hact⟩)
    (fun ⟨α, _, hg, hact⟩ ↦ ⟨α, algEquiv_submatrix21_of_traceAction rfl rfl hM hg hact⟩)

/-- Subcase `(E₂, E₁)`: every matrix in `E(E₂, E₁)` equals `B_{3,7}^{α, β, γ}` with
`γ ≠ 0 ∨ α * β ≠ 1`. -/
theorem eq_dim3B37_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 2, .E 1]) (BlockIdx [.E 2, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 2, .E 1] M) :
    ∃ α β γ : F, (γ ≠ 0 ∨ α * β ≠ 1) ∧ M = (dim3B37Matrix F α β γ).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm := by
  let e := blockIdxEquivFinThree21 (t₀ := .E 2) (t₁ := .E 1) rfl rfl
  set α := M (e 2) (e 0); set β := M (e 0) (e 2); set γ := M (e 1) (e 2)
  obtain ⟨hMd0, hMd1, _, r₁, r₂, hdet⟩ := isBlockTraceMatrix_finThree21_entries rfl rfl hM
  have h00 : M (e 0) (e 0) = 1 := (hMd0 0 0).trans (by simp)
  have h10 : M (e 1) (e 0) = 0 := (hMd0 1 0).trans (by simp)
  have h22 : M (e 2) (e 2) = 1 := hMd1.trans (by simp)
  have hcond : γ ≠ 0 ∨ α * β ≠ 1 := by
    by_contra! h0; rcases h0 with ⟨hγ, hab⟩
    have hprop (r : Fin 3) : M (e r) (e 2) = β * M (e r) (e 0) := by
      fin_cases r
      · simp [h00, β]
      · simp [h10, show M (e 1) (e 2) = 0 from hγ]
      · dsimp; rw [h22]; change 1 = β * α; rw [mul_comm, hab]
    exact hdet (by rw [hprop r₁, hprop r₂]; ring)
  refine ⟨α, β, γ, hcond, ext_isBlockTraceMatrix_finThree21 rfl rfl hM
    ((isBlockTraceMatrix_dim3B37Matrix_iff iRoot α β γ).mpr hcond) ?_ ?_ ?_⟩ <;> simp [α, β, γ, e]

/-- Subcase `(E₂, E₁)`: every block-canonical matrix in `E(E₂, E₁)` gives an algebra isomorphic to
`B_{3,7}^{α, β, γ}` (`γ ≠ 0 ∨ α * β ≠ 1`). -/
theorem nonempty_algEquiv_dim3B37_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 2, .E 1]) (BlockIdx [.E 2, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 2, .E 1] M) :
    ∃ α β γ : F, (γ ≠ 0 ∨ α * β ≠ 1) ∧ Nonempty (colOfMatrix M ≃ₙₐ[F] dim3B37Alg F α β γ) :=
  let ⟨α, β, γ, hcond, hEq⟩ := eq_dim3B37_of_isBlockTraceMatrix hM
  ⟨α, β, γ, hcond, ⟨hEq ▸ colOfMatrixSubmatrixEquiv (blockIdxEquivFinThree21 rfl rfl).symm _⟩⟩

section AlgLevelOrbitReductions
variable {F A : Type*} [Field F] [IsAlgClosed F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]

/-- Algebra-level subcase `(O₂, O₁)`: any algebra with `Δ(A) = [O₂, O₁]` is isomorphic to `B_{3,1}`
or `B_{3,2}`. -/
theorem nonempty_algEquiv_dim3B31_or_dim3B32_of_deltaTrace (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hτ : deltaTrace F A = [.O 2, .O 1]) :
    Nonempty (A ≃ₙₐ[F] dim3B31Alg F) ∨ Nonempty (A ≃ₙₐ[F] dim3B32Alg F iRoot) := by
  obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
  exact (nonempty_algEquiv_dim3B31_or_dim3B32_of_isBlockTraceMatrix hchar hi hM).imp
    (fun ⟨φ⟩ ↦ ⟨(equivColOfMatrix b hb).trans φ⟩) (fun ⟨φ⟩ ↦ ⟨(equivColOfMatrix b hb).trans φ⟩)

/-- Algebra-level subcase `(O₂, E₁)`: any algebra with `Δ(A) = [O₂, E₁]` is isomorphic to
`B_{3,3}^α` (`α ≠ 0`) or `B_{3,4}`. -/
theorem nonempty_algEquiv_dim3B33_or_dim3B34_of_deltaTrace (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hτ : deltaTrace F A = [.O 2, .E 1]) :
    (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3B33Alg F α)) ∨
      Nonempty (A ≃ₙₐ[F] dim3B34Alg F iRoot) := by
  obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
  exact (nonempty_algEquiv_dim3B33_or_dim3B34_of_isBlockTraceMatrix hchar hi hM).imp
    (fun ⟨α, hα, ⟨φ⟩⟩ ↦ ⟨α, hα, ⟨(equivColOfMatrix b hb).trans φ⟩⟩)
    (fun ⟨φ⟩ ↦ ⟨(equivColOfMatrix b hb).trans φ⟩)

/-- Algebra-level subcase `(E₂, O₁)`: any algebra with `Δ(A) = [E₂, O₁]` is isomorphic to
`B_{3,5}^{α, β}` (`α ≠ 0 ∨ β ≠ 0`) or `B_{3,6}^α`. -/
theorem nonempty_algEquiv_dim3B35_or_dim3B36_of_deltaTrace (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hτ : deltaTrace F A = [.E 2, .O 1]) :
    (∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧ Nonempty (A ≃ₙₐ[F] dim3B35Alg F α β)) ∨
      (∃ α : F, Nonempty (A ≃ₙₐ[F] dim3B36Alg F α)) := by
  obtain ⟨_, hi⟩ := exists_sq_eq_neg_one (F := F)
  obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
  exact (nonempty_algEquiv_dim3B35_or_dim3B36_of_isBlockTraceMatrix hM).imp
    (fun ⟨α, β, hab, ⟨φ⟩⟩ ↦ ⟨α, β, hab, ⟨(equivColOfMatrix b hb).trans φ⟩⟩)
    (fun ⟨α, ⟨φ⟩⟩ ↦ ⟨α, ⟨(equivColOfMatrix b hb).trans φ⟩⟩)

/-- Algebra-level subcase `(E₂, E₁)`: any algebra with `Δ(A) = [E₂, E₁]` is isomorphic to
`B_{3,7}^{α, β, γ}` (`γ ≠ 0 ∨ α * β ≠ 1`). -/
theorem nonempty_algEquiv_dim3B37_of_deltaTrace (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hτ : deltaTrace F A = [.E 2, .E 1]) :
    ∃ α β γ : F, (γ ≠ 0 ∨ α * β ≠ 1) ∧ Nonempty (A ≃ₙₐ[F] dim3B37Alg F α β γ) := by
  obtain ⟨_, hi⟩ := exists_sq_eq_neg_one (F := F)
  obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
  obtain ⟨α, β, γ, hcond, ⟨φ⟩⟩ := nonempty_algEquiv_dim3B37_of_isBlockTraceMatrix hM
  exact ⟨α, β, γ, hcond, ⟨(equivColOfMatrix b hb).trans φ⟩⟩

end AlgLevelOrbitReductions

/-! ### 5. Exact isomorphism criteria and pairwise separation -/

private theorem isEmpty_algEquiv_O2_nonIso_iso {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) (hv₁ : t₁.IsValid)
    {M N : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 2, t₁]
      (M.submatrix (blockIdxEquivFinThree21 rfl h₁).symm (blockIdxEquivFinThree21 rfl h₁).symm))
    (hN : IsBlockTraceMatrix F iRoot [.O 2, t₁]
      (N.submatrix (blockIdxEquivFinThree21 rfl h₁).symm (blockIdxEquivFinThree21 rfl h₁).symm))
    (hMs : M 0 2 ^ 2 + M 1 2 ^ 2 = 1) (hNs : N 0 2 ^ 2 + N 1 2 ^ 2 = 0) :
    IsEmpty (colOfMatrix M ≃ₙₐ[F] colOfMatrix N) := ⟨fun φ ↦ by
  obtain ⟨g, hg, hact⟩ :=
    (nonempty_algEquiv_submatrix21_iff rfl h₁ (by simp) hv₁ hi hM hN).mp ⟨φ⟩
  obtain ⟨C, lam, hlam, hC, x, hx, rfl, _, _⟩ := eq_block21GL_of_mem_blockDiagSubgroup rfl h₁
    (mem_blockDiagSubgroup_of_mem_traceGroup_21 rfl h₁ hg)
  have hsq := traceAction_block21GL_sq_add_sq rfl h₁ hlam hC hx (isBlockTraceMatrix_iff.mp hM).2.1
  rw [hact] at hsq
  have h0 : N 0 2 ^ 2 + N 1 2 ^ 2 = lam⁻¹ * x ^ 4 * (M 0 2 ^ 2 + M 1 2 ^ 2) := by simpa using hsq
  rw [hNs, hMs, mul_one] at h0
  exact mul_ne_zero (inv_ne_zero hlam) (pow_ne_zero 4 hx) h0.symm⟩

/-- `B_{3,1}` and `B_{3,2}` (`iRoot² = -1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B31_dim3B32 {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    IsEmpty (dim3B31Alg F ≃ₙₐ[F] dim3B32Alg F iRoot) :=
  isEmpty_algEquiv_O2_nonIso_iso hi rfl (by simp)
    (isBlockTraceMatrix_dim3B31Matrix iRoot) (isBlockTraceMatrix_dim3B32Matrix iRoot)
    (by simp) (by simp [hi])

/-- `B_{3,3}^α` (`α ≠ 0`) and `B_{3,4}` (`iRoot² = -1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B33_dim3B34 {F : Type*} [Field F] {α iRoot : F} (hα : α ≠ 0)
    (hi : iRoot ^ 2 = -1) : IsEmpty (dim3B33Alg F α ≃ₙₐ[F] dim3B34Alg F iRoot) :=
  isEmpty_algEquiv_O2_nonIso_iso hi rfl (by simp)
    ((isBlockTraceMatrix_dim3B33Matrix_iff iRoot α).mpr hα)
    (isBlockTraceMatrix_dim3B34Matrix iRoot) (by simp) (by simp [hi])

/-- Orbit characterization in `E(O₂, E₁)`: `B_{3,3}^α` and `B_{3,3}^{α'}` lie in the same
`G(O₂, E₁)`-orbit iff `α' = α`. -/
theorem exists_traceGroup_dim3B33_iff {F : Type*} [Field F] (iRoot : F) {α α' : F} (hα : α ≠ 0) :
    (∃ g ∈ traceGroup F iRoot [.O 2, .E 1], traceAction g ((dim3B33Matrix F α).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) =
      (dim3B33Matrix F α').submatrix (blockIdxEquivFinThree21 rfl rfl).symm
        (blockIdxEquivFinThree21 rfl rfl).symm) ↔ α' = α := by
  refine ⟨fun ⟨g, hg, hact⟩ ↦ ?_, fun h ↦ h ▸ ⟨1, one_mem _, traceAction_one _⟩⟩
  obtain ⟨C, lam, hlam, hC, x, hx, rfl, _, hA₁⟩ := eq_block21GL_of_mem_blockDiagSubgroup rfl rfl
    (mem_blockDiagSubgroup_of_mem_traceGroup_21 rfl rfl hg)
  have hx1 : x = 1 := eq_one_of_isBlockAutMatrix_E1 hA₁; subst hx1
  have hrep :=
    (isBlockTraceMatrix_iff.mp ((isBlockTraceMatrix_dim3B33Matrix_iff iRoot α).mpr hα)).2.1
  have hsq := traceAction_block21GL_sq_add_sq rfl rfl hlam hC hx hrep
  obtain ⟨_, _, h20⟩ := traceAction_block21GL_entries rfl rfl hlam hC hx hrep
  rw [hact] at hsq h20
  have hlam' : lam = 1 := inv_eq_one.mp (by simpa using hsq.symm)
  have hα' : α' = lam * α := by simpa using h20
  rw [hα', hlam', one_mul]

/-- Exact isomorphism criterion in `B_{3,3}^α` (`α, α' ≠ 0`): `B_{3,3}^α ≅ B_{3,3}^{α'}` iff
`α' = α`. -/
theorem nonempty_algEquiv_dim3B33_iff {F : Type*} [Field F] [IsAlgClosed F] {α α' : F}
    (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Nonempty (dim3B33Alg F α ≃ₙₐ[F] dim3B33Alg F α') ↔ α' = α :=
  let ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  (nonempty_algEquiv_submatrix21_iff rfl rfl (by simp) (by simp) hi
    ((isBlockTraceMatrix_dim3B33Matrix_iff iRoot α).mpr hα)
    ((isBlockTraceMatrix_dim3B33Matrix_iff iRoot α').mpr hα')).trans
    (exists_traceGroup_dim3B33_iff iRoot hα)

private theorem eq_e2_block21GL_of_mem_traceGroup {F : Type*} [Field F] {iRoot : F}
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1) {g : GL (BlockIdx [.E 2, t₁]) F}
    (hg : g ∈ traceGroup F iRoot [.E 2, t₁]) :
    ∃ (ε : F) (hε : ε = 1 ∨ ε = -1) (x : F) (hx : x ≠ 0),
      g = block21GL rfl h₁ one_ne_zero (e2AutMat_transpose_mul hε) hx ∧
      IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x) := by
  obtain ⟨C, lam, hlam, hC, x, hx, rfl, hA₀, hA₁⟩ := eq_block21GL_of_mem_blockDiagSubgroup rfl h₁
    (mem_blockDiagSubgroup_of_mem_traceGroup_21 rfl h₁ hg)
  have hEq : (Matrix.of fun i j : Fin (CanonicalRankOneType.E 2).dim ↦
      C (Fin.cast (rfl : (CanonicalRankOneType.E 2).dim = 2) i)
        (Fin.cast (rfl : (CanonicalRankOneType.E 2).dim = 2) j)) = C := by ext i j; rfl
  have hA₀' : IsBlockAutMatrix F iRoot (.E 2) C := hEq ▸ hA₀
  obtain ⟨ε, hε, rfl⟩ := (isEAlgAutMatrix_two_iff C).mp ((isBlockAutMatrix_E_iff iRoot).mp hA₀')
  have hlam1 : lam = 1 := by
    have h00 := congrArg (fun N ↦ N 0 0) hC; rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
    simpa [e2AutMat] using h00.symm
  subst hlam1; exact ⟨ε, hε, x, hx, rfl, hA₁⟩

/-- `B_{3,5}^{α, β}` (`α ≠ 0 ∨ β ≠ 0`) and `B_{3,6}^{α'}` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim3B35_dim3B36 {F : Type*} [Field F] [IsAlgClosed F] {α β α' : F}
    (h : α ≠ 0 ∨ β ≠ 0) : IsEmpty (dim3B35Alg F α β ≃ₙₐ[F] dim3B36Alg F α') := ⟨fun φ ↦ by
  obtain ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  obtain ⟨g, hg, hact⟩ := (nonempty_algEquiv_submatrix21_iff rfl rfl (by simp) (by simp) hi
    ((isBlockTraceMatrix_dim3B35Matrix_iff iRoot α β).mpr h)
    (isBlockTraceMatrix_dim3B36Matrix iRoot α')).mp ⟨φ⟩
  obtain ⟨ε, hε, x, hx, rfl, _⟩ := eq_e2_block21GL_of_mem_traceGroup rfl hg
  obtain ⟨_, _, h20⟩ := traceAction_block21GL_entries rfl rfl one_ne_zero
    (e2AutMat_transpose_mul hε) hx
    (isBlockTraceMatrix_iff.mp ((isBlockTraceMatrix_dim3B35Matrix_iff iRoot α β).mpr h)).2.1
  rw [hact] at h20; exact inv_ne_zero hx (by simpa using h20.symm)⟩

/-- Orbit characterization in `E(E₂, O₁)` for `B_{3,5}`: `B_{3,5}^{α, β}` and `B_{3,5}^{α', β'}`
lie in the same `G(E₂, O₁)`-orbit iff `α' = α ∧ (β' = β ∨ β' = -β)`. -/
theorem exists_traceGroup_dim3B35_iff {F : Type*} [Field F] (iRoot : F) {α β α' β' : F}
    (h : α ≠ 0 ∨ β ≠ 0) :
    (∃ g ∈ traceGroup F iRoot [.E 2, .O 1], traceAction g ((dim3B35Matrix F α β).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) =
      (dim3B35Matrix F α' β').submatrix (blockIdxEquivFinThree21 rfl rfl).symm
        (blockIdxEquivFinThree21 rfl rfl).symm) ↔ α' = α ∧ (β' = β ∨ β' = -β) := by
  have hM := (isBlockTraceMatrix_dim3B35Matrix_iff iRoot α β).mpr h
  refine ⟨fun ⟨g, hg, hact⟩ ↦ ?_, ?_⟩
  · obtain ⟨ε, hε, x, hx, rfl, _⟩ := eq_e2_block21GL_of_mem_traceGroup rfl hg
    obtain ⟨h02, h12, h20⟩ := traceAction_block21GL_entries rfl rfl one_ne_zero
      (e2AutMat_transpose_mul hε) hx (isBlockTraceMatrix_iff.mp hM).2.1
    rw [hact] at h02 h12 h20
    have hx1 : x = 1 := inv_eq_one.mp (by simpa using h20.symm); subst hx1
    refine ⟨by simpa [e2AutMat] using h02, ?_⟩
    have hβ : β' = ε * β := by simpa [e2AutMat] using h12
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using hβ)
    · exact Or.inr (by simpa using hβ)
  · rintro ⟨hα', hβ' | hβ'⟩
    · rw [hα', hβ']; exact ⟨1, one_mem _, traceAction_one _⟩
    · rw [hα', hβ']
      exact traceAction_block21GL_eq_submatrix rfl rfl one_ne_zero
        (e2AutMat_transpose_mul (Or.inr rfl)) one_ne_zero
        (isBlockAutMatrix_E2_e2AutMat iRoot (Or.inr rfl)) (isBlockAutMatrix_O1 iRoot one_ne_zero)
        hM ((isBlockTraceMatrix_dim3B35Matrix_iff iRoot α (-β)).mpr (h.imp_right neg_ne_zero.mpr))
        (by simp [e2AutMat]) (by simp [e2AutMat]) (by simp)

/-- Exact isomorphism criterion in `B_{3,5}^{α, β}` (`α ≠ 0 ∨ β ≠ 0`, `α' ≠ 0 ∨ β' ≠ 0`):
`B_{3,5}^{α, β} ≅ B_{3,5}^{α', β'}` iff `α' = α` and `β' = ±β`. -/
theorem nonempty_algEquiv_dim3B35_iff {F : Type*} [Field F] [IsAlgClosed F] {α β α' β' : F}
    (h : α ≠ 0 ∨ β ≠ 0) (h' : α' ≠ 0 ∨ β' ≠ 0) :
    Nonempty (dim3B35Alg F α β ≃ₙₐ[F] dim3B35Alg F α' β') ↔ α' = α ∧ (β' = β ∨ β' = -β) :=
  let ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  (nonempty_algEquiv_submatrix21_iff rfl rfl (by simp) (by simp) hi
    ((isBlockTraceMatrix_dim3B35Matrix_iff iRoot α β).mpr h)
    ((isBlockTraceMatrix_dim3B35Matrix_iff iRoot α' β').mpr h')).trans
    (exists_traceGroup_dim3B35_iff iRoot h)

/-- Orbit characterization in `E(E₂, O₁)` for `B_{3,6}` (`iRoot² = -1`): `B_{3,6}^α` and
`B_{3,6}^{α'}` lie in the same `G(E₂, O₁)`-orbit iff `α' = α ∨ α' = -α`. -/
theorem exists_traceGroup_dim3B36_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (α α' : F) :
    (∃ g ∈ traceGroup F iRoot [.E 2, .O 1], traceAction g ((dim3B36Matrix F α).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) =
      (dim3B36Matrix F α').submatrix (blockIdxEquivFinThree21 rfl rfl).symm
        (blockIdxEquivFinThree21 rfl rfl).symm) ↔ α' = α ∨ α' = -α := by
  have hM := isBlockTraceMatrix_dim3B36Matrix iRoot α
  refine ⟨fun ⟨g, hg, hact⟩ ↦ ?_, ?_⟩
  · obtain ⟨ε, hε, x, hx, rfl, _⟩ := eq_e2_block21GL_of_mem_traceGroup rfl hg
    obtain ⟨h02, h12, _⟩ := traceAction_block21GL_entries rfl rfl one_ne_zero
      (e2AutMat_transpose_mul hε) hx (isBlockTraceMatrix_iff.mp hM).2.1
    rw [hact] at h02 h12
    have hα' : α' = x ^ 2 * α := by simpa [e2AutMat] using h02
    have hx2 : x ^ 2 * ε = 1 := by simpa [e2AutMat] using h12.symm
    rcases hε with rfl | rfl
    · exact Or.inl (by rw [mul_one] at hx2; rw [hα', hx2, one_mul])
    · exact Or.inr (by have hsq : x ^ 2 = -1 := by linear_combination -hx2
                       rw [hα', hsq]; ring)
  · rintro (hα' | hα')
    · rw [hα']; exact ⟨1, one_mem _, traceAction_one _⟩
    · rw [hα']
      have hi_nz : iRoot ≠ 0 := fun h0 ↦ neg_ne_zero.mpr one_ne_zero (by rw [← hi, h0]; ring)
      exact traceAction_block21GL_eq_submatrix rfl rfl one_ne_zero
        (e2AutMat_transpose_mul (Or.inr rfl)) hi_nz
        (isBlockAutMatrix_E2_e2AutMat iRoot (Or.inr rfl)) (isBlockAutMatrix_O1 iRoot hi_nz) hM
        (isBlockTraceMatrix_dim3B36Matrix iRoot (-α)) (by simp [e2AutMat, hi])
        (by simp [e2AutMat, hi]) (by simp)

/-- Exact isomorphism criterion in `B_{3,6}^α`: `B_{3,6}^α ≅ B_{3,6}^{α'}` iff `α' = ±α`. -/
theorem nonempty_algEquiv_dim3B36_iff {F : Type*} [Field F] [IsAlgClosed F] (α α' : F) :
    Nonempty (dim3B36Alg F α ≃ₙₐ[F] dim3B36Alg F α') ↔ α' = α ∨ α' = -α :=
  let ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  (nonempty_algEquiv_submatrix21_iff rfl rfl (by simp) (by simp) hi
    (isBlockTraceMatrix_dim3B36Matrix iRoot α) (isBlockTraceMatrix_dim3B36Matrix iRoot α')).trans
    (exists_traceGroup_dim3B36_iff hi α α')

/-- Orbit characterization in `E(E₂, E₁)`: `B_{3,7}^{α, β, γ}` and `B_{3,7}^{α', β', γ'}` lie in
the same `G(E₂, E₁)`-orbit iff `α' = α ∧ β' = β ∧ (γ' = γ ∨ γ' = -γ)`. -/
theorem exists_traceGroup_dim3B37_iff {F : Type*} [Field F] (iRoot : F) {α β γ α' β' γ' : F}
    (h : γ ≠ 0 ∨ α * β ≠ 1) :
    (∃ g ∈ traceGroup F iRoot [.E 2, .E 1], traceAction g ((dim3B37Matrix F α β γ).submatrix
      (blockIdxEquivFinThree21 rfl rfl).symm (blockIdxEquivFinThree21 rfl rfl).symm) =
      (dim3B37Matrix F α' β' γ').submatrix (blockIdxEquivFinThree21 rfl rfl).symm
        (blockIdxEquivFinThree21 rfl rfl).symm) ↔ α' = α ∧ β' = β ∧ (γ' = γ ∨ γ' = -γ) := by
  have hM := (isBlockTraceMatrix_dim3B37Matrix_iff iRoot α β γ).mpr h
  refine ⟨fun ⟨g, hg, hact⟩ ↦ ?_, ?_⟩
  · obtain ⟨ε, hε, x, hx, rfl, hA₁⟩ := eq_e2_block21GL_of_mem_traceGroup rfl hg
    have hx1 : x = 1 := eq_one_of_isBlockAutMatrix_E1 hA₁; subst hx1
    obtain ⟨h02, h12, h20⟩ := traceAction_block21GL_entries rfl rfl one_ne_zero
      (e2AutMat_transpose_mul hε) hx (isBlockTraceMatrix_iff.mp hM).2.1
    rw [hact] at h02 h12 h20
    refine ⟨by simpa using h20, by simpa [e2AutMat] using h02, ?_⟩
    have hγ : γ' = ε * γ := by simpa [e2AutMat] using h12
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using hγ)
    · exact Or.inr (by simpa using hγ)
  · rintro ⟨hα', hβ', hγ' | hγ'⟩
    · rw [hα', hβ', hγ']; exact ⟨1, one_mem _, traceAction_one _⟩
    · rw [hα', hβ', hγ']
      exact traceAction_block21GL_eq_submatrix rfl rfl one_ne_zero
        (e2AutMat_transpose_mul (Or.inr rfl)) one_ne_zero
        (isBlockAutMatrix_E2_e2AutMat iRoot (Or.inr rfl)) (isBlockAutMatrix_E1 iRoot) hM
        ((isBlockTraceMatrix_dim3B37Matrix_iff iRoot α β (-γ)).mpr (h.imp_left neg_ne_zero.mpr))
        (by simp [e2AutMat]) (by simp [e2AutMat]) (by simp)

/-- Exact isomorphism criterion in `B_{3,7}^{α, β, γ}` (`γ ≠ 0 ∨ α * β ≠ 1`,
`γ' ≠ 0 ∨ α' * β' ≠ 1`): `B_{3,7}^{α, β, γ} ≅ B_{3,7}^{α', β', γ'}` iff `α' = α`, `β' = β`, and
`γ' = ±γ`. -/
theorem nonempty_algEquiv_dim3B37_iff {F : Type*} [Field F] [IsAlgClosed F]
    {α β γ α' β' γ' : F} (h : γ ≠ 0 ∨ α * β ≠ 1) (h' : γ' ≠ 0 ∨ α' * β' ≠ 1) :
    Nonempty (dim3B37Alg F α β γ ≃ₙₐ[F] dim3B37Alg F α' β' γ') ↔
      α' = α ∧ β' = β ∧ (γ' = γ ∨ γ' = -γ) :=
  let ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  (nonempty_algEquiv_submatrix21_iff rfl rfl (by simp) (by simp) hi
    ((isBlockTraceMatrix_dim3B37Matrix_iff iRoot α β γ).mpr h)
    ((isBlockTraceMatrix_dim3B37Matrix_iff iRoot α' β' γ').mpr h')).trans
    (exists_traceGroup_dim3B37_iff iRoot h)

end Papers.arxiv_2303_00862
