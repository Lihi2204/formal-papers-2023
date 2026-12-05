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
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.BlockNormalForm
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.DeltaTrace
public import Papers.arxiv_2303_00862.RankOneModels
public import Papers.arxiv_2303_00862.RankOneOrder
public import Papers.arxiv_2303_00862.TraceGroup
public import Papers.arxiv_2303_00862.TraceOrbits

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Non-Degenerate Evolution Algebras

Formalization of Section 3 (`arXiv:2303.00862v1`, lines 816–925), with exact `A_{2,2}^α` and
`A_{2,3}^{α, β}` isomorphism criteria and a disproof of line 916, under standard Lean axioms.

## Source correspondence & errata
- `main.tex` (`arXiv:2303.00862v1`, Section 3, lines 816–925).
- `arXiv:2303.00862v1` (line 916) omits `A_{2,2}^α ≅ A_{2,2}^{-α}` (`diag(-1, 1) ∈ G_D(O₁, E₁)`),
  refuted when `ringChar F ≠ 2` (`dim2_a22_literal_L916_false`).
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. Reindexing helpers for `colOfMatrix` and `BlockIdx` -/

/-- Reindexing `colOfMatrix M` along `e : ι₁ ≃ ι₂`. -/
def colOfMatrixSubmatrixEquiv {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [CommRing R]
    (e : ι₁ ≃ ι₂) (M : Matrix ι₂ ι₂ R) : colOfMatrix (M.submatrix e e) ≃ₙₐ[R] colOfMatrix M where
  toFun x j := x (e.symm j); invFun y i := y (e i)
  left_inv _ := (funext fun _ ↦ by simp); right_inv _ := (funext fun _ ↦ by simp)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_mul' x y := funext fun j ↦ by
    change (x * y) (e.symm j) = ∑ k : ι₂, M j k * (x (e.symm k) * y (e.symm k))
    rw [colOfMatrix_mul_apply]; exact Fintype.sum_equiv e _ _ fun i ↦ by simp
@[simp, grind =] theorem colOfMatrixSubmatrixEquiv_apply {ι₁ ι₂ R : Type*} [Fintype ι₁]
    [Fintype ι₂] [CommRing R] (e : ι₁ ≃ ι₂) (M : Matrix ι₂ ι₂ R) (x : _) (j : ι₂) :
    colOfMatrixSubmatrixEquiv e M x j = x (e.symm j) := (rfl)
@[simp, grind =] theorem colOfMatrixSubmatrixEquiv_symm_apply {ι₁ ι₂ R : Type*} [Fintype ι₁]
    [Fintype ι₂] [CommRing R] (e : ι₁ ≃ ι₂) (M : Matrix ι₂ ι₂ R) (y : _) (i : ι₁) :
    (colOfMatrixSubmatrixEquiv e M).symm y i = y (e i) := (rfl)
@[simp, grind =] theorem colOfMatrixSubmatrixEquiv_basis {ι₁ ι₂ R : Type*} [Fintype ι₁]
    [Fintype ι₂] [CommRing R] (e : ι₁ ≃ ι₂) (M : Matrix ι₂ ι₂ R) (i : ι₁) :
    colOfMatrixSubmatrixEquiv e M (colStdBasis (M.submatrix e e) i) = colStdBasis M (e i) := by
  classical
  funext j; simp [colStdBasis_apply, Equiv.symm_apply_eq]

/-- Canonical equivalence `Fin 2 ≃ BlockIdx [t₀, t₁]` when both tags have dimension `1`. -/
def blockIdxEquivFinTwo {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) :
    Fin 2 ≃ BlockIdx [t₀, t₁] where
  toFun i := ⟨⟨i.val, i.isLt⟩, ⟨0, by fin_cases i <;> simp [h₀, h₁]⟩⟩
  invFun p := ⟨p.1.val, p.1.isLt⟩; left_inv _ := Fin.ext rfl
  right_inv := fun ⟨k, j⟩ ↦ Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (Eq.symm
    (by have hk := j.isLt; fin_cases k <;> simp [h₀, h₁] at hk <;> omega)))
@[simp, grind =] theorem blockIdxEquivFinTwo_fst_val {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (i : Fin 2) :
    (blockIdxEquivFinTwo h₀ h₁ i).1.val = i.val := (rfl)
@[simp, grind =] theorem blockIdxEquivFinTwo_zero {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) :
    blockIdxEquivFinTwo h₀ h₁ 0 = ⟨0, ⟨0, by simp [h₀]⟩⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinTwo_one {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) :
    blockIdxEquivFinTwo h₀ h₁ 1 = ⟨1, ⟨0, by simp [h₁]⟩⟩ := (rfl)
@[simp, grind =] theorem blockIdxEquivFinTwo_symm_apply {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (p : BlockIdx [t₀, t₁]) :
    (blockIdxEquivFinTwo h₀ h₁).symm p = ⟨p.1.val, p.1.isLt⟩ := (rfl)

private theorem fin_one_eq_zero {n : ℕ} (hn : n = 1) (i : Fin n) : i = ⟨0, by omega⟩ :=
  Fin.ext (by have := i.isLt; omega)
private theorem ext_blockIdx_finTwo {F : Type*} {t₀ t₁ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) {M N : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (h : ∀ i j : Fin 2, M (blockIdxEquivFinTwo h₀ h₁ i) (blockIdxEquivFinTwo h₀ h₁ j) =
      N (blockIdxEquivFinTwo h₀ h₁ i) (blockIdxEquivFinTwo h₀ h₁ j)) : M = N := by
  ext p q; rw [← (blockIdxEquivFinTwo h₀ h₁).apply_symm_apply p,
    ← (blockIdxEquivFinTwo h₀ h₁).apply_symm_apply q]; exact h _ _
private theorem finrank_span_pair_map {F A B : Type*} [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (φ : A ≃ₙₐ[F] B) (x y : A) :
    Module.finrank F (Submodule.span F {φ x, φ y}) =
      Module.finrank F (Submodule.span F {x, y}) := by
  let e := NonAssocAlgebra.toLinearEquiv φ
  rw [← show (Submodule.span F {x, y}).map e.toLinearMap = Submodule.span F {φ x, φ y} by
    rw [Submodule.map_span, Set.image_pair]; rfl,
    (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]

/-! ### 2. Canonical 2-dimensional evolution algebras and their invariants -/

/-- Column-convention structure matrix `[[0, 1], [1, 0]]` of `A_{2,1}`. -/
def dim2A21Matrix (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R := exampleRMatrixB R
theorem dim2A21Matrix_def (R : Type*) [Zero R] [One R] :
    dim2A21Matrix R = exampleRMatrixB R := (rfl)
@[simp, grind =] theorem dim2A21Matrix_apply {R : Type*} [Zero R] [One R] (i j : Fin 2) :
    dim2A21Matrix R i j = if i ≠ j then 1 else 0 := exampleRMatrixB_apply i j
/-- The canonical 2-dimensional evolution algebra `A_{2,1}` (`e₀² = e₁, e₁² = e₀`). -/
abbrev dim2A21Alg (R : Type*) [Zero R] [One R] : Type _ := colOfMatrix (dim2A21Matrix R)
/-- Column-convention structure matrix `[[0, α], [1, 1]]` of `A_{2,2}^α`. -/
def dim2A22Matrix (R : Type*) [Zero R] [One R] (α : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else α) else 1
theorem dim2A22Matrix_def (R : Type*) [Zero R] [One R] (α : R) : dim2A22Matrix R α =
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else α) else 1 := (rfl)
@[simp, grind =] theorem dim2A22Matrix_apply {R : Type*} [Zero R] [One R] (α : R) (i j : Fin 2) :
    dim2A22Matrix R α i j = if i = 0 then (if j = 0 then 0 else α) else 1 := (rfl)
/-- The canonical 2-dimensional evolution algebra `A_{2,2}^α` (`e₀² = e₁, e₁² = α e₀ + e₁`). -/
abbrev dim2A22Alg (R : Type*) [Zero R] [One R] (α : R) : Type _ := colOfMatrix (dim2A22Matrix R α)
/-- Column-convention structure matrix `[[1, α], [β, 1]]` of `A_{2,3}^{α, β}`. -/
def dim2A23Matrix (R : Type*) [One R] (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 then α else β
theorem dim2A23Matrix_def (R : Type*) [One R] (α β : R) : dim2A23Matrix R α β =
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 then α else β := (rfl)
@[simp, grind =] theorem dim2A23Matrix_apply {R : Type*} [One R] (α β : R) (i j : Fin 2) :
    dim2A23Matrix R α β i j = if i = j then 1 else if i = 0 then α else β := (rfl)
/-- The canonical 2-dimensional evolution algebra `A_{2,3}^{α, β}`. -/
abbrev dim2A23Alg (R : Type*) [One R] (α β : R) : Type _ := colOfMatrix (dim2A23Matrix R α β)

private theorem finrank_span_mul_self_fin_two_iff {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) : Module.finrank F (Submodule.span F
      {colStdBasis M 0 * colStdBasis M 0, colStdBasis M 1 * colStdBasis M 1}) = 2 ↔
      M 0 0 * M 1 1 ≠ M 0 1 * M 1 0 := by
  let v₀ := colStdBasis M 0 * colStdBasis M 0; let v₁ := colStdBasis M 1 * colStdBasis M 1
  have hv₀ (k : Fin 2) : v₀ k = M k 0 := colStdBasis_mul_self_apply M 0 k
  have hv₁ (k : Fin 2) : v₁ k = M k 1 := colStdBasis_mul_self_apply M 1 k
  refine ⟨fun hdim hdet ↦ ?_, fun hdet ↦ ?_⟩
  · have hle {w : colOfMatrix M} (h0 : v₀ ∈ Submodule.span F {w})
        (h1 : v₁ ∈ Submodule.span F {w}) : False := by
      have hm := Submodule.finrank_mono (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h0, h1⟩))
      have hw : Module.finrank F (Submodule.span F {w}) ≤ 1 :=
        Or.elim (eq_or_ne w 0) (fun h ↦ by
          rw [h, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1)
          fun h ↦ (finrank_span_singleton h).le
      change Module.finrank F (Submodule.span F {v₀, v₁}) = 2 at hdim; omega
    rcases eq_or_ne v₀ 0 with hv0 | hv0
    · exact hle (hv0 ▸ Submodule.zero_mem _) (Submodule.mem_span_singleton_self _)
    · obtain ⟨a, ha⟩ : ∃ a : Fin 2, M a 0 ≠ 0 := by
        by_contra! h; exact hv0 (funext fun k ↦ (hv₀ k).trans (h k))
      have hsmul : M a 0 • v₁ = M a 1 • v₀ := funext fun k ↦ by
        simp only [colOfMatrix_smul_apply, hv₀, hv₁]; fin_cases a <;> fin_cases k <;> dsimp <;>
          first | exact mul_comm _ _ | linear_combination hdet | linear_combination -hdet
      exact hle (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton.mpr
        ⟨(M a 0)⁻¹ * M a 1, by rw [mul_smul, ← hsmul, inv_smul_smul₀ ha]⟩)
  · have hli : LinearIndependent F ![v₀, v₁] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrFun hg 0; have h1 := congrFun hg 1; have hd := sub_ne_zero.mpr hdet
      simp only [Fin.sum_univ_two, colOfMatrix_add_apply, colOfMatrix_smul_apply,
        colOfMatrix_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv₀, hv₁] at h0 h1
      fin_cases i <;> exact (mul_eq_zero.mp (by first
        | exact show g 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 by
            linear_combination M 1 1 * h0 - M 0 1 * h1
        | exact show g 1 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 by
            linear_combination M 0 0 * h1 - M 1 0 * h0)).resolve_right hd
    rw [← show Set.range ![v₀, v₁] = {v₀, v₁} by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
private theorem isBlockTraceMatrix_finTwo_submatrix {F : Type*} [Field F] (iRoot : F)
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) {M : Matrix (Fin 2) _ F}
    (hd₀ : M 0 0 = t₀.toMatrix F iRoot ⟨0, by simp [h₀]⟩ ⟨0, by simp [h₀]⟩)
    (hd₁ : M 1 1 = t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩)
    (hdet : M 0 0 * M 1 1 ≠ M 0 1 * M 1 0) : IsBlockTraceMatrix F iRoot [t₀, t₁]
      (M.submatrix (blockIdxEquivFinTwo h₀ h₁).symm (blockIdxEquivFinTwo h₀ h₁).symm) := by
  let φ := colOfMatrixSubmatrixEquiv (blockIdxEquivFinTwo h₀ h₁).symm M
  refine isBlockTraceMatrix_iff.mpr ⟨fun k i j ↦ ?_, hasRepeatedBlockCols_iff.mpr
    fun _ k j₁ j₂ ↦ ?_, (NonAssocAlgebra.isNonDegenerate_congr φ).mpr
    ((isNonDegenerate_colOfMatrix_iff M).mpr fun j ↦ by
      by_contra! hall; have := hall 0; have := hall 1; fin_cases j <;> exact hdet (by simp_all)),
    fun k₁ k₂ hk _ _ ↦ ?_⟩
  · fin_cases k <;> rw [fin_one_eq_zero (by assumption) i,
      fin_one_eq_zero (by assumption) j] <;> assumption
  · fin_cases k <;> rw [fin_one_eq_zero (by assumption) j₁, fin_one_eq_zero (by assumption) j₂]
  · rw [← finrank_span_pair_map φ, map_mul φ, map_mul φ, colOfMatrixSubmatrixEquiv_basis,
      colOfMatrixSubmatrixEquiv_basis]
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact (hk rfl).elim |
      exact (finrank_span_mul_self_fin_two_iff M).mpr hdet |
      (rw [Set.pair_comm]; exact (finrank_span_mul_self_fin_two_iff M).mpr hdet)
private theorem deltaTrace_finTwo_of_isBlockTraceMatrix {F : Type*} [Field F]
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀ = .O 1 ∨ t₀ = .E 1) (h₁ : t₁ = .O 1 ∨ t₁ = .E 1)
    (hge : rankOneTypeGE t₀ t₁) {M : Matrix (Fin 2) (Fin 2) F}
    (hd₀ : M 0 0 = t₀.toMatrix F 0 ⟨0, by rcases h₀ with rfl | rfl <;> decide⟩
      ⟨0, by rcases h₀ with rfl | rfl <;> decide⟩)
    (hd₁ : M 1 1 = t₁.toMatrix F 0 ⟨0, by rcases h₁ with rfl | rfl <;> decide⟩
      ⟨0, by rcases h₁ with rfl | rfl <;> decide⟩)
    (hdet : M 0 0 * M 1 1 ≠ M 0 1 * M 1 0) : deltaTrace F (colOfMatrix M) = [t₀, t₁] := by
  have hd0 : t₀.dim = 1 := by rcases h₀ with rfl | rfl <;> rfl
  have hd1 : t₁.dim = 1 := by rcases h₁ with rfl | rfl <;> rfl
  have hM' := isBlockTraceMatrix_finTwo_submatrix (0 : F) hd0 hd1 hd₀ hd₁ hdet
  have hE := isStandardDecomp_blockSubmodule (fun _ ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> [rcases h₀ with rfl | rfl; rcases h₁ with rfl | rfl] <;> simp) hM'
  have htag_k (k : Fin 2) :
      canonicalRankOneType F (AssocAlg hE.isInternal k) = ([t₀, t₁] : List _).get k :=
    (canonicalRankOneType_congr (assocAlgEquivBlockToAlg (isBlockTraceMatrix_iff.mp hM').1 k)).trans
      (by fin_cases k <;> [rcases h₀ with rfl | rfl; rcases h₁ with rfl | rfl] <;> first
        | exact canonicalRankOneType_matZeroAlg F 1
        | exact canonicalRankOneType_matEAlg F (by decide))
  rw [← deltaTrace_congr (colOfMatrixSubmatrixEquiv (blockIdxEquivFinTwo hd0 hd1).symm M),
    deltaTrace_eq_decompDeltaTrace (isEvolutionAlgebra_colOfMatrix _)
      (isBlockTraceMatrix_iff.mp hM').2.2.1 hE]
  have hperm : (decompDeltaTrace F hE.isInternal).Perm [t₀, t₁] := Multiset.coe_eq_coe.mp (by
    rw [decompDeltaTrace_def, Multiset.sort_eq]
    exact congrArg Multiset.ofList (by simp [List.ofFn_succ, htag_k]))
  exact hperm.eq_of_pairwise' (decompDeltaTrace_sorted F hE.isInternal) (List.pairwise_cons.mpr
    ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ hge, List.pairwise_singleton _ _⟩)

/-- `dim2A21Alg F` is non-degenerate over every field `F`. -/
theorem isNonDegenerate_dim2A21Alg (F : Type*) [Field F] :
    NonAssocAlgebra.IsNonDegenerate F (dim2A21Alg F) := isNonDegenerate_exampleRMatrixB F
/-- `dim2A21Alg F` has dimension `2`. -/
theorem finrank_dim2A21Alg (F : Type*) [Field F] : Module.finrank F (dim2A21Alg F) = 2 :=
  (finrank_colOfMatrix _).trans (Fintype.card_fin 2)
/-- The `Δ`-trace of `A_{2,1}` is `[O₁, O₁]`. -/
theorem deltaTrace_dim2A21Alg (F : Type*) [Field F] : deltaTrace F (dim2A21Alg F) = [.O 1, .O 1] :=
  deltaTrace_finTwo_of_isBlockTraceMatrix (.inl rfl) (.inl rfl) (by decide) (by simp) (by simp)
    (by simp)
/-- The `δ`-index of `A_{2,1}` is `[1, 1]`. -/
theorem deltaIndex_dim2A21Alg (F : Type*) [Field F] : deltaIndex F (dim2A21Alg F) = [1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim2A21Alg]; rfl
/-- `dim2A22Alg F α` is non-degenerate whenever `α ≠ 0`. -/
theorem isNonDegenerate_dim2A22Alg {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    NonAssocAlgebra.IsNonDegenerate F (dim2A22Alg F α) := (isNonDegenerate_colOfMatrix_iff _).mpr
  fun j ↦ by fin_cases j <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp [hα]⟩]
/-- `dim2A22Alg F α` has dimension `2`. -/
theorem finrank_dim2A22Alg (F : Type*) [Field F] (α : F) :
    Module.finrank F (dim2A22Alg F α) = 2 := (finrank_colOfMatrix _).trans (Fintype.card_fin 2)
/-- The `Δ`-trace of `A_{2,2}^α` (`α ≠ 0`) is `[O₁, E₁]`. -/
theorem deltaTrace_dim2A22Alg {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    deltaTrace F (dim2A22Alg F α) = [.O 1, .E 1] :=
  deltaTrace_finTwo_of_isBlockTraceMatrix (.inl rfl) (.inr rfl) (by decide) (by simp) (by simp)
    (by simp [hα.symm])
/-- The `δ`-index of `A_{2,2}^α` (`α ≠ 0`) is `[1, 1]`. -/
theorem deltaIndex_dim2A22Alg {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    deltaIndex F (dim2A22Alg F α) = [1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim2A22Alg hα]; rfl
/-- `dim2A23Alg F α β` is non-degenerate for all `α, β : F`. -/
theorem isNonDegenerate_dim2A23Alg (F : Type*) [Field F] (α β : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim2A23Alg F α β) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ ⟨j, by simp⟩
/-- `dim2A23Alg F α β` has dimension `2`. -/
theorem finrank_dim2A23Alg (F : Type*) [Field F] (α β : F) :
    Module.finrank F (dim2A23Alg F α β) = 2 := (finrank_colOfMatrix _).trans (Fintype.card_fin 2)
/-- The `Δ`-trace of `A_{2,3}^{α, β}` (`α * β ≠ 1`) is `[E₁, E₁]`. -/
theorem deltaTrace_dim2A23Alg {F : Type*} [Field F] {α β : F} (h : α * β ≠ 1) :
    deltaTrace F (dim2A23Alg F α β) = [.E 1, .E 1] :=
  deltaTrace_finTwo_of_isBlockTraceMatrix (.inr rfl) (.inr rfl) (by decide) (by simp) (by simp)
    (by simpa using h.symm)
/-- The `δ`-index of `A_{2,3}^{α, β}` (`α * β ≠ 1`) is `[1, 1]`. -/
theorem deltaIndex_dim2A23Alg {F : Type*} [Field F] {α β : F} (h : α * β ≠ 1) :
    deltaIndex F (dim2A23Alg F α β) = [1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim2A23Alg h]; rfl

private noncomputable def assocAlgTopEquiv {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {E : Fin 1 → Submodule F A} (hInt : DirectSum.IsInternal E) :
    AssocAlg hInt 0 ≃ₙₐ[F] A := by
  have htop : E 0 = ⊤ := by have hs := hInt.submodule_iSup_eq_top; rwa [iSup_unique] at hs
  refine { (assocAlgLinearEquiv hInt 0).trans
      ((LinearEquiv.ofEq (E 0) ⊤ htop).trans Submodule.topEquiv) with map_mul' := fun x y ↦ ?_ }
  change (assocAlgLinearEquiv hInt 0 (x * y) : A) =
    (assocAlgLinearEquiv hInt 0 x : A) * (assocAlgLinearEquiv hInt 0 y : A)
  have hmem : (assocAlgLinearEquiv hInt 0 x : A) * (assocAlgLinearEquiv hInt 0 y : A) ∈ E 0 := by
    let S : Submodule F A := E 0; change _ ∈ S; rw [show S = ⊤ from htop]; trivial
  rw [assocAlgLinearEquiv_mul, decompProj_mem_self hInt hmem]
private theorem finrank_sq_eq_one_of_const_mul_self {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (v : colOfMatrix M) (hv : v ≠ 0)
    (h0 : ∃ j : Fin n, colStdBasis M j * colStdBasis M j = v)
    (hall : ∀ j : Fin n, colStdBasis M j * colStdBasis M j = v) :
    Module.finrank F (NonAssocAlgebra.squareSubmodule F (colOfMatrix M)) = 1 := by
  rw [show NonAssocAlgebra.squareSubmodule F (colOfMatrix M) = Submodule.span F {v} from
    le_antisymm (by rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
                    intro x _ y _; rw [(isNaturalBasis_colStdBasis _).mul_eq_sum_repr]
                    exact Submodule.sum_mem _ fun j _ ↦ by
                      rw [hall j]; exact Submodule.smul_mem _ _ (by simp))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (let ⟨j, hj⟩ := h0; hj ▸ NonAssocAlgebra.mul_mem_squareSubmodule (R := F) _ _))),
    finrank_span_singleton hv]
private theorem deltaTrace_eq_singleton_of_finrank_sq_eq_one {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1) :
    deltaTrace F A = [canonicalRankOneType F A] := by
  let E : Fin 1 → Submodule F A := fun _ ↦ ⊤
  have hInt : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_def.mpr fun i ↦ by simp [E, Subsingleton.elim _ i], ciSup_const⟩
  obtain ⟨_, b, hb⟩ := EvolutionAlgebra.isEvolutionAlgebra_iff_exists_basis.mp hEvo
  have hE : IsStandardDecomp F A E := (isStandardDecomp_iff E).mpr ⟨hInt,
    (isStandardDecompConditions_iff E).mpr ⟨fun k ↦ by
        rw [show E k = Submodule.span F (b '' Set.univ) by rw [Set.image_univ, b.span_eq]]
        exact IsExtendingEvolutionSubspace.of_basis_image b hb Set.univ,
      fun _ ↦ by rwa [← NonAssocAlgebra.squareSubmodule_def],
      fun i j h ↦ (h (Subsingleton.elim i j)).elim, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩⟩
  rw [deltaTrace_eq_decompDeltaTrace hEvo hnd hE, decompDeltaTrace_def,
    show List.ofFn (fun i : Fin 1 ↦ canonicalRankOneType F (AssocAlg hE.isInternal i)) =
        [canonicalRankOneType F A] by
      simp [canonicalRankOneType_congr (assocAlgTopEquiv hE.isInternal)]]
  exact Multiset.sort_singleton _ _

/-- The `Δ`-trace of `E₂` is `[E₂]`. -/
theorem deltaTrace_matEAlg_two (F : Type*) [Field F] : deltaTrace F (matEAlg F 2) = [.E 2] := by
  have hsq := finrank_sq_eq_one_of_const_mul_self (colStdBasis (eAlgMatrix F 2) 0)
    ((colStdBasis (eAlgMatrix F 2)).ne_zero 0) ⟨0, colStdBasis_mul_self_matEAlg (by decide) 0⟩
    fun j ↦ colStdBasis_mul_self_matEAlg (by decide) j
  rw [deltaTrace_eq_singleton_of_finrank_sq_eq_one (isEvolutionAlgebra_colOfMatrix _)
    (isNonDegenerate_matEAlg (by decide)) hsq, canonicalRankOneType_matEAlg F (by decide)]
/-- The `δ`-index of `E₂` is `[2]`. -/
theorem deltaIndex_matEAlg_two (F : Type*) [Field F] : deltaIndex F (matEAlg F 2) = [2] := by
  rw [← deltaTrace_map_dim, deltaTrace_matEAlg_two]; rfl
/-- The `Δ`-trace of `I₂` (`iRoot² = -1`) is `[I₂]`. -/
theorem deltaTrace_matIAlg_two {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaTrace F (matIAlg F 2 iRoot) = [.I 2] := by
  let v : matIAlg F 2 iRoot :=
    colStdBasis (iAlgMatrix F 2 iRoot) 0 + iRoot • colStdBasis (iAlgMatrix F 2 iRoot) 1
  have hsq := finrank_sq_eq_one_of_const_mul_self v
    (fun h0 ↦ by have h := congrFun h0 0; simp [v, colStdBasis_apply] at h)
    ⟨0, colStdBasis_mul_self_matIAlg (by decide) iRoot 0⟩
    fun j ↦ colStdBasis_mul_self_matIAlg (by decide) iRoot j
  rw [deltaTrace_eq_singleton_of_finrank_sq_eq_one (isEvolutionAlgebra_colOfMatrix _)
    (isNonDegenerate_matIAlg (by decide) iRoot) hsq, canonicalRankOneType_matIAlg F (by decide) hi]
/-- The `δ`-index of `I₂` (`iRoot² = -1`) is `[2]`. -/
theorem deltaIndex_matIAlg_two {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1) :
    deltaIndex F (matIAlg F 2 iRoot) = [2] := by
  rw [← deltaTrace_map_dim, deltaTrace_matIAlg_two hi]; rfl

/-! ### 3. Subcase reductions (`δ = (1, 1)` and `δ = (2)`) -/

section DimTwoAlg
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]

private theorem exists_finrank_sq_eq_one_of_deltaTrace_singleton
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {t : CanonicalRankOneType} (hτ : deltaTrace F A = [t]) :
    Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1 ∧ canonicalRankOneType F A = t := by
  obtain ⟨r, E, hE, _, hof⟩ := exists_antitone_trace_isStandardDecomp hEvo hnd
  rw [hτ] at hof; have hr : r = 1 := by simpa using congrArg List.length hof
  subst hr; have hsq := hE.conditions.finrank_sq_eq_one 0
  rw [show E 0 = ⊤ by have hs := hE.isInternal.submodule_iSup_eq_top; rwa [iSup_unique] at hs,
    ← NonAssocAlgebra.squareSubmodule_def] at hsq
  exact ⟨hsq, (canonicalRankOneType_congr (assocAlgTopEquiv hE.isInternal)).symm.trans
    (by simpa using congrArg List.head? hof)⟩

/-- Every 2-dimensional non-degenerate evolution algebra has `δ`-index `[1, 1]` or `[2]`. -/
theorem deltaIndex_dim_two_cases (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hdim : Module.finrank F A = 2) :
    deltaIndex F A = [1, 1] ∨ deltaIndex F A = [2] := by
  have hsum : (deltaIndex F A).sum = 2 := (deltaIndex_sum_eq_finrank hEvo hnd).trans hdim
  match h : deltaIndex F A with
  | [] => simp [h] at hsum
  | [a] => right; simp [h] at hsum; simp [hsum]
  | [a, b] =>
    have := pos_of_mem_deltaIndex (by simp [h] : a ∈ deltaIndex F A)
    have := pos_of_mem_deltaIndex (by simp [h] : b ∈ deltaIndex F A)
    simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inl (congrArg₂ List.cons (by omega) (congrArg (· :: []) (by omega)))
  | a :: b :: c :: _ =>
    have := pos_of_mem_deltaIndex (by simp [h] : a ∈ deltaIndex F A)
    have := pos_of_mem_deltaIndex (by simp [h] : b ∈ deltaIndex F A)
    have := pos_of_mem_deltaIndex (by simp [h] : c ∈ deltaIndex F A)
    simp only [h, List.sum_cons] at hsum; omega

/-- Every 2-dimensional non-degenerate evolution algebra has `Δ`-trace in
`{[O₁, O₁], [O₁, E₁], [E₁, E₁], [E₂], [I₂]}`. -/
theorem deltaTrace_dim_two_cases (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hdim : Module.finrank F A = 2) :
    deltaTrace F A = [.O 1, .O 1] ∨ deltaTrace F A = [.O 1, .E 1] ∨
      deltaTrace F A = [.E 1, .E 1] ∨ deltaTrace F A = [.E 2] ∨ deltaTrace F A = [.I 2] := by
  have hmap := deltaTrace_map_dim F A; have hsort := deltaTrace_sorted F A
  have hval : ∀ t ∈ deltaTrace F A, t.IsValid := fun _ ht ↦ isValid_of_mem_deltaTrace ht
  rcases deltaIndex_dim_two_cases hEvo hnd hdim with h11 | h2
  · rw [h11] at hmap; match h : deltaTrace F A with
    | [] | [_] | _ :: _ :: _ :: _ => simp [h] at hmap
    | [t₀, t₁] =>
      rw [h, List.map_cons, List.map_cons, List.map_nil, List.cons.injEq, List.cons.injEq] at hmap
      rcases hmap with ⟨hd0, hd1, _⟩
      have hv0 := hval t₀ (by simp [h]); have hv1 := hval t₁ (by simp [h])
      have hge : rankOneTypeGE t₀ t₁ := (List.pairwise_cons.mp (h ▸ hsort)).1 _ (by simp)
      cases t₀ <;> cases t₁ <;> simp only [CanonicalRankOneType.dim_O, CanonicalRankOneType.dim_E,
          CanonicalRankOneType.dim_I] at hd0 hd1 <;> subst hd0 <;> subst hd1 <;>
        simp only [CanonicalRankOneType.isValid_I, CanonicalRankOneType.isValid_O,
          CanonicalRankOneType.isValid_E] at hv0 hv1 <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
          exact absurd hge (by decide) | omega
  · rw [h2] at hmap; match h : deltaTrace F A with
    | [] | _ :: _ :: _ => simp [h] at hmap
    | [t] =>
      rw [h, List.map_cons, List.map_nil, List.cons.injEq] at hmap; cases t with
      | O n =>
        rw [CanonicalRankOneType.dim_O] at hmap; obtain ⟨hd, _⟩ := hmap; subst hd
        obtain ⟨hsq1, htag⟩ := exists_finrank_sq_eq_one_of_deltaTrace_singleton hEvo hnd h
        have hne : NonAssocAlgebra.squareSubmodule F A ≠ ⊥ := fun hb ↦ by
          rw [hb, finrank_bot] at hsq1; omega
        by_cases hsq2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
            (NonAssocAlgebra.squareSubmodule F A) = ⊥ <;> [rw [canonicalRankOneType_eq_I hne hsq2]
              at htag; rw [canonicalRankOneType_eq_E hne hsq2] at htag] <;> exact nomatch htag
      | E n => rw [CanonicalRankOneType.dim_E] at hmap; simp [hmap.1]
      | I n => rw [CanonicalRankOneType.dim_I] at hmap; simp [hmap.1]

end DimTwoAlg

private noncomputable def diagBlockGL {F : Type*} [Field F] {t₀ t₁ : CanonicalRankOneType}
    {x₀ x₁ : F} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) : GL (BlockIdx [t₀, t₁]) F where
  val := Matrix.diagonal fun p ↦ if p.1.val = 0 then x₀ else x₁
  inv := Matrix.diagonal fun p ↦ if p.1.val = 0 then x₀⁻¹ else x₁⁻¹
  val_inv := (by rw [Matrix.diagonal_mul_diagonal]; ext p q; rcases eq_or_ne p q with rfl | h <;>
    [(simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> simp [*]); simp [h]])
  inv_val := (by rw [Matrix.diagonal_mul_diagonal]; ext p q; rcases eq_or_ne p q with rfl | h <;>
    [(simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> simp [*]); simp [h]])

section FinTwoBlocks
variable {F : Type*} [Field F] {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1)
include h₀ h₁

private theorem diagBlockGL_eq_blockDiagonal' {x₀ x₁ : F} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) :
    (diagBlockGL (t₀ := t₀) (t₁ := t₁) hx₀ hx₁ : Matrix _ _ F) = Matrix.blockDiagonal'
      (fun k : Fin ([t₀, t₁].length) ↦ (Matrix.of fun _ _ ↦ if k.val = 0 then x₀ else x₁ :
        Matrix (Fin ([t₀, t₁].get k).dim) (Fin ([t₀, t₁].get k).dim) F)) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; by_cases hk : k₁ = k₂
  · subst hk; have hi : i₁ = i₂ := by
      fin_cases k₁
      · exact (fin_one_eq_zero h₀ _).trans (fin_one_eq_zero h₀ _).symm
      · exact (fin_one_eq_zero h₁ _).trans (fin_one_eq_zero h₁ _).symm
    subst hi; simp [diagBlockGL, Matrix.blockDiagonal'_apply_eq]
  · have hne : (⟨k₁, i₁⟩ : BlockIdx [t₀, t₁]) ≠ ⟨k₂, i₂⟩ := fun h ↦ hk (congrArg Sigma.fst h)
    simp [diagBlockGL, Matrix.diagonal_apply_ne _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hk]
private theorem traceAction_diagBlockGL_e {x₀ x₁ : F} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0)
    (M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F) (i j : Fin 2) :
    traceAction (diagBlockGL hx₀ hx₁) M (blockIdxEquivFinTwo h₀ h₁ i)
        (blockIdxEquivFinTwo h₀ h₁ j) = (if i = 0 then x₀⁻¹ else x₁⁻¹) *
      M (blockIdxEquivFinTwo h₀ h₁ i) (blockIdxEquivFinTwo h₀ h₁ j) *
      (if j = 0 then x₀ ^ 2 else x₁ ^ 2) := by
  let g : GL (BlockIdx [t₀, t₁]) F := diagBlockGL hx₀ hx₁
  let D₂ : BlockIdx [t₀, t₁] → F := fun r ↦ if r.1.val = 0 then x₀ ^ 2 else x₁ ^ 2
  have hhad : hadamardSq (g : Matrix _ _ F) = Matrix.diagonal D₂ := by
    ext r s; rw [hadamardSq_apply]; rcases eq_or_ne r s with rfl | hrs
    · simp only [g, diagBlockGL, Units.val_mk, Matrix.diagonal_apply_eq, D₂]; split_ifs <;> rfl
    · simp [D₂, g, diagBlockGL, Matrix.diagonal_apply_ne _ hrs]
  change traceAction g M _ _ = _; rw [traceAction_eq_gl_inv, hhad,
    show ((g⁻¹ : GL (BlockIdx [t₀, t₁]) F) : Matrix _ _ F) = Matrix.diagonal fun
      (r : BlockIdx [t₀, t₁]) ↦ if r.1.val = 0 then x₀⁻¹ else x₁⁻¹ from rfl,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [D₂, blockIdxEquivFinTwo_fst_val, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod]
private theorem traceAction_diagBlockGL_submatrix {iRoot : F} {x₀ x₁ : F} (hx₀ : x₀ ≠ 0)
    (hx₁ : x₁ ≠ 0) (hA₀ : IsBlockAutMatrix F iRoot t₀ (Matrix.of fun _ _ ↦ x₀))
    (hA₁ : IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x₁))
    {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F} {N : Matrix (Fin 2) (Fin 2) F}
    (hact : ∀ i j : Fin 2, (if i = 0 then x₀⁻¹ else x₁⁻¹) * M (blockIdxEquivFinTwo h₀ h₁ i)
      (blockIdxEquivFinTwo h₀ h₁ j) * (if j = 0 then x₀ ^ 2 else x₁ ^ 2) = N i j) :
    ∃ g ∈ traceGroup F iRoot [t₀, t₁], traceAction g M =
      N.submatrix (blockIdxEquivFinTwo h₀ h₁).symm (blockIdxEquivFinTwo h₀ h₁).symm :=
  ⟨diagBlockGL hx₀ hx₁, blockDiagSubgroup_le_traceGroup F iRoot [t₀, t₁]
    (mem_blockDiagSubgroup_iff.mpr ⟨_, diagBlockGL_eq_blockDiagonal' h₀ h₁ hx₀ hx₁,
      fun k ↦ by fin_cases k <;> [simpa using hA₀; simpa using hA₁]⟩),
    ext_blockIdx_finTwo h₀ h₁ fun i j ↦ by
      rw [traceAction_diagBlockGL_e, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]; exact hact i j⟩
private theorem eq_diagBlockGL_of_mem_blockDiagSubgroup {iRoot : F}
    {d : GL (BlockIdx [t₀, t₁]) F} (hd : d ∈ blockDiagSubgroup F iRoot [t₀, t₁]) :
    ∃ (x₀ x₁ : F) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0), d = diagBlockGL hx₀ hx₁ ∧
      IsBlockAutMatrix F iRoot t₀ (Matrix.of fun _ _ ↦ x₀) ∧
      IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x₁) := by
  rcases mem_blockDiagSubgroup_iff.mp hd with ⟨D, hdM, hAut⟩
  let x₀ : F := D 0 ⟨0, by simp [h₀]⟩ ⟨0, by simp [h₀]⟩
  let x₁ : F := D 1 ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩
  have hsq_nz (k : Fin 2) (z : Fin ([t₀, t₁].get k).dim) : D k z z ≠ 0 := by
    rcases (isBlockAutMatrix_iff.mp (hAut k)).2 with ⟨lam, hlam, hC⟩
    have h00 := congrArg (fun N ↦ N z z) hC; rw [Matrix.mul_apply, Fintype.sum_eq_single z] at h00
    · simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00; exact fun h0 ↦ hlam (by rw [← h00, h0, zero_mul])
    · intro r hr; fin_cases k
      · exact absurd ((fin_one_eq_zero h₀ r).trans (fin_one_eq_zero h₀ z).symm) hr
      · exact absurd ((fin_one_eq_zero h₁ r).trans (fin_one_eq_zero h₁ z).symm) hr
  have hD (k : Fin 2) (hk : ([t₀, t₁].get k).dim = 1) (c : F)
      (hc : c = D k ⟨0, hk.symm ▸ Nat.zero_lt_one⟩ ⟨0, hk.symm ▸ Nat.zero_lt_one⟩) :
      D k = Matrix.of fun _ _ ↦ c := by
    ext a b; rw [fin_one_eq_zero hk a, fin_one_eq_zero hk b, hc]; rfl
  have hx₀ := hsq_nz 0 ⟨0, by simp [h₀]⟩; have hx₁ := hsq_nz 1 ⟨0, by simp [h₁]⟩
  have hD₀ := hD 0 h₀ x₀ rfl; have hD₁ := hD 1 h₁ x₁ rfl
  refine ⟨x₀, x₁, hx₀, hx₁, Units.ext (hdM.trans ?_), ?_, ?_⟩
  · rw [show D = fun k ↦ (Matrix.of fun _ _ ↦ if k.val = 0 then x₀ else x₁ :
      Matrix (Fin ([t₀, t₁].get k).dim) (Fin ([t₀, t₁].get k).dim) F) from
      funext fun k ↦ by fin_cases k <;> assumption, ← diagBlockGL_eq_blockDiagonal' h₀ h₁ hx₀ hx₁]
  · change IsBlockAutMatrix F iRoot ([t₀, t₁].get 0) (Matrix.of fun _ _ ↦ x₀)
    rw [← hD₀]; exact hAut 0
  · change IsBlockAutMatrix F iRoot ([t₀, t₁].get 1) (Matrix.of fun _ _ ↦ x₁)
    rw [← hD₁]; exact hAut 1
private theorem isBlockTraceMatrix_finTwo_entries {iRoot : F}
    {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁] M) :
    M (blockIdxEquivFinTwo h₀ h₁ 0) (blockIdxEquivFinTwo h₀ h₁ 0) =
      t₀.toMatrix F iRoot ⟨0, by simp [h₀]⟩ ⟨0, by simp [h₀]⟩ ∧
    M (blockIdxEquivFinTwo h₀ h₁ 1) (blockIdxEquivFinTwo h₀ h₁ 1) =
      t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩ ∧
    M (blockIdxEquivFinTwo h₀ h₁ 0) (blockIdxEquivFinTwo h₀ h₁ 0) *
      M (blockIdxEquivFinTwo h₀ h₁ 1) (blockIdxEquivFinTwo h₀ h₁ 1) ≠
    M (blockIdxEquivFinTwo h₀ h₁ 0) (blockIdxEquivFinTwo h₀ h₁ 1) *
      M (blockIdxEquivFinTwo h₀ h₁ 1) (blockIdxEquivFinTwo h₀ h₁ 0) := by
  let e := blockIdxEquivFinTwo h₀ h₁; let φ := colOfMatrixSubmatrixEquiv e M
  exact ⟨(isBlockTraceMatrix_iff.mp hM).1 0 _ _, (isBlockTraceMatrix_iff.mp hM).1 1 _ _,
    (finrank_span_mul_self_fin_two_iff (M.submatrix e e)).mp (by
      rw [← finrank_span_pair_map φ, map_mul φ, map_mul φ, colOfMatrixSubmatrixEquiv_basis,
        colOfMatrixSubmatrixEquiv_basis]
      exact (isBlockTraceMatrix_iff.mp hM).2.2.2 0 1 (by simp) _ _)⟩
private theorem algEquiv_submatrix_of_traceAction {iRoot : F}
    {M : Matrix (BlockIdx [t₀, t₁]) (BlockIdx [t₀, t₁]) F} {N : Matrix (Fin 2) (Fin 2) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁] M) {g : GL (BlockIdx [t₀, t₁]) F}
    (hg : g ∈ traceGroup F iRoot [t₀, t₁]) (hact : traceAction g M =
      N.submatrix (blockIdxEquivFinTwo h₀ h₁).symm (blockIdxEquivFinTwo h₀ h₁).symm) :
    Nonempty (colOfMatrix M ≃ₙₐ[F] colOfMatrix N) :=
  ⟨(colOfMatrixEquivOfTraceAction (isBlockTraceMatrix_iff.mp hM).2.1 hg).symm.trans
    (hact ▸ colOfMatrixSubmatrixEquiv (blockIdxEquivFinTwo h₀ h₁).symm N)⟩

end FinTwoBlocks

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
private theorem finTwo_offDiag_ne_zero {F : Type*} [Field F] {iRoot : F}
    {t₁ : CanonicalRankOneType} (h₁ : t₁.dim = 1)
    {M : Matrix (BlockIdx [.O 1, t₁]) (BlockIdx [.O 1, t₁]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, t₁] M) :
    M (blockIdxEquivFinTwo rfl h₁ 0) (blockIdxEquivFinTwo rfl h₁ 0) = 0 ∧
      M (blockIdxEquivFinTwo rfl h₁ 1) (blockIdxEquivFinTwo rfl h₁ 1) =
        t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩ ∧
      M (blockIdxEquivFinTwo rfl h₁ 0) (blockIdxEquivFinTwo rfl h₁ 1) ≠ 0 ∧
      M (blockIdxEquivFinTwo rfl h₁ 1) (blockIdxEquivFinTwo rfl h₁ 0) ≠ 0 := by
  obtain ⟨h00', h11', hdet⟩ := isBlockTraceMatrix_finTwo_entries rfl h₁ hM
  have h00 : M (blockIdxEquivFinTwo rfl h₁ 0) (blockIdxEquivFinTwo rfl h₁ 0) = 0 :=
    h00'.trans (by simp)
  rw [h00, zero_mul] at hdet
  exact ⟨h00, h11', fun h ↦ hdet (by rw [h, zero_mul]), fun h ↦ hdet (by rw [h, mul_zero])⟩

/-- Subcase `(O₁, O₁)`: every matrix in `E(O₁, O₁)` lies in the `G_D(O₁, O₁)`-orbit of
`A_{2,1}`. -/
theorem exists_traceGroup_dim2A21_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1]) (BlockIdx [.O 1, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1] M) :
    ∃ g ∈ traceGroup F iRoot [.O 1, .O 1], traceAction g M = (dim2A21Matrix F).submatrix
      (blockIdxEquivFinTwo rfl rfl).symm (blockIdxEquivFinTwo rfl rfl).symm := by
  let e := blockIdxEquivFinTwo (t₀ := .O 1) (t₁ := .O 1) rfl rfl
  obtain ⟨h00, h11', ha, hb⟩ := finTwo_offDiag_ne_zero rfl hM
  have h11 : M (e 1) (e 1) = 0 := h11'.trans (by simp)
  dsimp only [e] at h11; change M (e 0) (e 1) ≠ 0 at ha; change M (e 1) (e 0) ≠ 0 at hb
  obtain ⟨x₁, hx₁_root⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (M (e 0) (e 1) * M (e 1) (e 0) ^ 2)⁻¹ : Polynomial F)
    (by rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 3)]; decide)
  have hx₁_cube : x₁ ^ 3 = (M (e 0) (e 1) * M (e 1) (e 0) ^ 2)⁻¹ :=
    sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hx₁_root)
  have hx₁ : x₁ ≠ 0 := fun h0 ↦ inv_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hb))
    (by rw [← hx₁_cube, h0]; ring)
  let x₂ : F := M (e 1) (e 0) * x₁ ^ 2; have hx₂ : x₂ ≠ 0 := mul_ne_zero hb (pow_ne_zero 2 hx₁)
  refine traceAction_diagBlockGL_submatrix rfl rfl hx₁ hx₂
    (isBlockAutMatrix_O1 iRoot hx₁) (isBlockAutMatrix_O1 iRoot hx₂) fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp [h00]
  · change x₁⁻¹ * M (e 0) (e 1) * x₂ ^ 2 = dim2A21Matrix F 0 1
    rw [show x₁⁻¹ * M (e 0) (e 1) * x₂ ^ 2 = M (e 0) (e 1) * M (e 1) (e 0) ^ 2 * x₁ ^ 3 by
      dsimp [x₂]; field_simp, hx₁_cube, mul_inv_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hb))]; simp
  · change x₂⁻¹ * M (e 1) (e 0) * x₁ ^ 2 = dim2A21Matrix F 1 0
    simp [dim2A21Matrix_apply]; dsimp [x₂]; field_simp [hb]
  · simp [h11]

/-- Subcase `(O₁, O₁)`: every block-canonical matrix in `E(O₁, O₁)` gives an algebra `≅ A_{2,1}`. -/
theorem nonempty_algEquiv_dim2A21_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1]) (BlockIdx [.O 1, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1] M) :
    Nonempty (colOfMatrix M ≃ₙₐ[F] dim2A21Alg F) :=
  let ⟨_, hg, hact⟩ := exists_traceGroup_dim2A21_of_isBlockTraceMatrix hM
  algEquiv_submatrix_of_traceAction rfl rfl hM hg hact

/-- Subcase `(O₁, E₁)`: every matrix in `E(O₁, E₁)` lies in the `G_D(O₁, E₁)`-orbit of
`A_{2,2}^α` for some `α ≠ 0`. -/
theorem exists_traceGroup_dim2A22_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .E 1]) (BlockIdx [.O 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .E 1] M) :
    ∃ (α : F) (g : GL (BlockIdx [.O 1, .E 1]) F), α ≠ 0 ∧
      g ∈ traceGroup F iRoot [.O 1, .E 1] ∧ traceAction g M = (dim2A22Matrix F α).submatrix
        (blockIdxEquivFinTwo rfl rfl).symm (blockIdxEquivFinTwo rfl rfl).symm := by
  let e := blockIdxEquivFinTwo (t₀ := .O 1) (t₁ := .E 1) rfl rfl
  obtain ⟨h00, h11', ha, hb⟩ := finTwo_offDiag_ne_zero rfl hM
  have h11 : M (e 1) (e 1) = 1 := h11'.trans (by simp)
  dsimp only [e] at h11; change M (e 0) (e 1) ≠ 0 at ha; change M (e 1) (e 0) ≠ 0 at hb
  obtain ⟨x₁, hx₁_sq⟩ := IsAlgClosed.isSquare (M (e 1) (e 0))⁻¹
  have hx₁ : x₁ ≠ 0 := fun h0 ↦ inv_ne_zero hb (by rw [hx₁_sq, h0, mul_zero])
  obtain ⟨g, hg, hact⟩ := traceAction_diagBlockGL_submatrix (M := M)
    (N := dim2A22Matrix F (x₁⁻¹ * M (e 0) (e 1))) rfl rfl hx₁ one_ne_zero
    (isBlockAutMatrix_O1 iRoot hx₁) (isBlockAutMatrix_E1 iRoot) fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [h00]
      · change x₁⁻¹ * M (e 0) (e 1) * (1 : F) ^ 2 = dim2A22Matrix F _ 0 1; simp
      · change (1 : F)⁻¹ * M (e 1) (e 0) * x₁ ^ 2 = dim2A22Matrix F _ 1 0
        simp [dim2A22Matrix_apply, sq, ← hx₁_sq, mul_inv_cancel₀ hb]
      · simp [h11]
  exact ⟨x₁⁻¹ * M (e 0) (e 1), g, mul_ne_zero (inv_ne_zero hx₁) ha, hg, hact⟩

/-- Subcase `(O₁, E₁)`: every block-canonical matrix in `E(O₁, E₁)` gives an algebra `≅ A_{2,2}^α`
for some `α ≠ 0`. -/
theorem nonempty_algEquiv_dim2A22_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .E 1]) (BlockIdx [.O 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .E 1] M) :
    ∃ α : F, α ≠ 0 ∧ Nonempty (colOfMatrix M ≃ₙₐ[F] dim2A22Alg F α) :=
  let ⟨α, _, hα, hg, hact⟩ := exists_traceGroup_dim2A22_of_isBlockTraceMatrix hM
  ⟨α, hα, algEquiv_submatrix_of_traceAction rfl rfl hM hg hact⟩

/-- Subcase `(E₁, E₁)`: every matrix in `E(E₁, E₁)` equals `A_{2,3}^{α, β}` (`α * β ≠ 1`). -/
theorem eq_dim2A23_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 1, .E 1]) (BlockIdx [.E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 1, .E 1] M) :
    ∃ α β : F, α * β ≠ 1 ∧ M = (dim2A23Matrix F α β).submatrix
      (blockIdxEquivFinTwo rfl rfl).symm (blockIdxEquivFinTwo rfl rfl).symm := by
  let e := blockIdxEquivFinTwo (t₀ := .E 1) (t₁ := .E 1) rfl rfl
  obtain ⟨h00', h11', hdet⟩ := isBlockTraceMatrix_finTwo_entries rfl rfl hM
  have h00 : M (e 0) (e 0) = 1 := h00'.trans (by simp)
  have h11 : M (e 1) (e 1) = 1 := h11'.trans (by simp)
  rw [h00, h11, one_mul] at hdet
  refine ⟨M (e 0) (e 1), M (e 1) (e 0), hdet.symm, ext_blockIdx_finTwo rfl rfl fun i j ↦ ?_⟩
  rw [Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> simp [e, h00, h11]

/-- Subcase `(E₁, E₁)`: every matrix in `E(E₁, E₁)` gives an algebra `≅ A_{2,3}^{α, β}`
(`α * β ≠ 1`). -/
theorem nonempty_algEquiv_dim2A23_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 1, .E 1]) (BlockIdx [.E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 1, .E 1] M) :
    ∃ α β : F, α * β ≠ 1 ∧ Nonempty (colOfMatrix M ≃ₙₐ[F] dim2A23Alg F α β) :=
  let ⟨α, β, hab, hMeq⟩ := eq_dim2A23_of_isBlockTraceMatrix hM
  ⟨α, β, hab, ⟨hMeq ▸ colOfMatrixSubmatrixEquiv (blockIdxEquivFinTwo rfl rfl).symm _⟩⟩

section AlgClosedDimTwo
variable {F A : Type*} [Field F] [IsAlgClosed F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]

private theorem nonempty_algEquiv_toAlg_of_deltaTrace_singleton (hchar : ringChar F ≠ 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {t : CanonicalRankOneType}
    (hτ : deltaTrace F A = [t]) : Nonempty (A ≃ₙₐ[F] t.toAlg F iRoot) :=
  let ⟨hsq, htagA⟩ := exists_finrank_sq_eq_one_of_deltaTrace_singleton hEvo hnd hτ
  let ⟨φ⟩ := equiv_toAlg_canonicalRankOneType hchar hi hEvo (Or.inr ⟨hnd, hsq⟩)
  ⟨htagA ▸ φ⟩

/-- Case `δ = (2)`, trace `[E₂]`: any algebra with `Δ(A) = [E₂]` is isomorphic to `E₂`. -/
theorem nonempty_algEquiv_matEAlg_two_of_deltaTrace (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hτ : deltaTrace F A = [.E 2]) : Nonempty (A ≃ₙₐ[F] matEAlg F 2) :=
  let ⟨_, hi⟩ := exists_sq_eq_neg_one (F := F)
  nonempty_algEquiv_toAlg_of_deltaTrace_singleton hchar hi hEvo hnd hτ

/-- Case `δ = (2)`, trace `[I₂]`: any algebra with `Δ(A) = [I₂]` is isomorphic to `I₂`. -/
theorem nonempty_algEquiv_matIAlg_two_of_deltaTrace (hchar : ringChar F ≠ 2) {iRoot : F}
    (hi : iRoot ^ 2 = -1) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hτ : deltaTrace F A = [.I 2]) :
    Nonempty (A ≃ₙₐ[F] matIAlg F 2 iRoot) :=
  nonempty_algEquiv_toAlg_of_deltaTrace_singleton hchar hi hEvo hnd hτ

/-! ### 4. Main 2D classification theorem, exact isomorphism conditions, and `A_{2,2}` erratum -/

/-- Classification of 2-dimensional non-degenerate evolution algebras over an algebraically closed
field of characteristic `≠ 2` into the five `Δ`-trace branches. -/
theorem dim2_classification_of_ringChar_ne_two (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    (hdim : Module.finrank F A = 2) {iRoot : F} (hi : iRoot ^ 2 = -1) :
    (deltaIndex F A = [1, 1] ∧
      ((deltaTrace F A = [.O 1, .O 1] ∧ Nonempty (A ≃ₙₐ[F] dim2A21Alg F)) ∨
       (deltaTrace F A = [.O 1, .E 1] ∧ ∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim2A22Alg F α)) ∨
       (deltaTrace F A = [.E 1, .E 1] ∧
         ∃ α β : F, α * β ≠ 1 ∧ Nonempty (A ≃ₙₐ[F] dim2A23Alg F α β)))) ∨
    (deltaIndex F A = [2] ∧
      ((deltaTrace F A = [.E 2] ∧ Nonempty (A ≃ₙₐ[F] matEAlg F 2)) ∨
       (deltaTrace F A = [.I 2] ∧ Nonempty (A ≃ₙₐ[F] matIAlg F 2 iRoot)))) := by
  rcases deltaTrace_dim_two_cases hEvo hnd hdim with hτ | hτ | hτ | hτ | hτ
  · obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
    obtain ⟨φ⟩ := nonempty_algEquiv_dim2A21_of_isBlockTraceMatrix hM
    exact Or.inl ⟨by rw [← deltaTrace_map_dim, hτ]; rfl,
      Or.inl ⟨hτ, ⟨(equivColOfMatrix b hb).trans φ⟩⟩⟩
  · obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
    obtain ⟨α, hα, ⟨φ⟩⟩ := nonempty_algEquiv_dim2A22_of_isBlockTraceMatrix hM
    exact Or.inl ⟨by rw [← deltaTrace_map_dim, hτ]; rfl,
      Or.inr (Or.inl ⟨hτ, α, hα, ⟨(equivColOfMatrix b hb).trans φ⟩⟩)⟩
  · obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
    obtain ⟨α, β, hab, ⟨φ⟩⟩ := nonempty_algEquiv_dim2A23_of_isBlockTraceMatrix hM
    exact Or.inl ⟨by rw [← deltaTrace_map_dim, hτ]; rfl,
      Or.inr (Or.inr ⟨hτ, α, β, hab, ⟨(equivColOfMatrix b hb).trans φ⟩⟩)⟩
  · exact Or.inr ⟨by rw [← deltaTrace_map_dim, hτ]; rfl,
      Or.inl ⟨hτ, nonempty_algEquiv_matEAlg_two_of_deltaTrace hchar hEvo hnd hτ⟩⟩
  · exact Or.inr ⟨by rw [← deltaTrace_map_dim, hτ]; rfl,
      Or.inr ⟨hτ, nonempty_algEquiv_matIAlg_two_of_deltaTrace hchar hi hEvo hnd hτ⟩⟩

end AlgClosedDimTwo

/-- Main 2-dimensional classification theorem (`arXiv:2303.00862v1`, Section 3, lines 895–924) over
an algebraically closed field of characteristic zero. -/
theorem dim2_classification {F A : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hdim : Module.finrank F A = 2)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    (deltaIndex F A = [1, 1] ∧
      ((deltaTrace F A = [.O 1, .O 1] ∧ Nonempty (A ≃ₙₐ[F] dim2A21Alg F)) ∨
       (deltaTrace F A = [.O 1, .E 1] ∧ ∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim2A22Alg F α)) ∨
       (deltaTrace F A = [.E 1, .E 1] ∧
         ∃ α β : F, α * β ≠ 1 ∧ Nonempty (A ≃ₙₐ[F] dim2A23Alg F α β)))) ∨
    (deltaIndex F A = [2] ∧
      ((deltaTrace F A = [.E 2] ∧ Nonempty (A ≃ₙₐ[F] matEAlg F 2)) ∨
       (deltaTrace F A = [.I 2] ∧ Nonempty (A ≃ₙₐ[F] matIAlg F 2 iRoot)))) :=
  dim2_classification_of_ringChar_ne_two (by rw [ringChar.eq_zero]; decide) hEvo hnd hdim hi

private theorem isEmpty_of_deltaTrace_eq {F A B : Type*} [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] [IsScalarTower F A A] [SMulCommClass F A A]
    [IsScalarTower F B B] [SMulCommClass F B B] [FiniteDimensional F A] [FiniteDimensional F B]
    {τ₁ τ₂ : List CanonicalRankOneType} (h₁ : deltaTrace F A = τ₁) (h₂ : deltaTrace F B = τ₂)
    (hne : τ₁ ≠ τ₂) : IsEmpty (A ≃ₙₐ[F] B) :=
  ⟨fun φ ↦ hne (h₁.symm.trans ((deltaTrace_congr φ).trans h₂))⟩

/-- `A_{2,1}` and `A_{2,2}^α` (`α ≠ 0`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A21_dim2A22 {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    IsEmpty (dim2A21Alg F ≃ₙₐ[F] dim2A22Alg F α) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A21Alg F) (deltaTrace_dim2A22Alg hα) (by simp)
/-- `A_{2,1}` and `A_{2,3}^{α, β}` (`α * β ≠ 1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A21_dim2A23 {F : Type*} [Field F] {α β : F} (h : α * β ≠ 1) :
    IsEmpty (dim2A21Alg F ≃ₙₐ[F] dim2A23Alg F α β) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A21Alg F) (deltaTrace_dim2A23Alg h) (by simp)
/-- `A_{2,1}` and `E₂` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A21_matEAlg_two (F : Type*) [Field F] :
    IsEmpty (dim2A21Alg F ≃ₙₐ[F] matEAlg F 2) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A21Alg F) (deltaTrace_matEAlg_two F) (by simp)
/-- `A_{2,1}` and `I₂` (`iRoot² = -1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A21_matIAlg_two {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) : IsEmpty (dim2A21Alg F ≃ₙₐ[F] matIAlg F 2 iRoot) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A21Alg F) (deltaTrace_matIAlg_two hi) (by simp)
/-- `A_{2,2}^α` (`α ≠ 0`) and `A_{2,3}^{β, γ}` (`β * γ ≠ 1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A22_dim2A23 {F : Type*} [Field F] {α β γ : F}
    (hα : α ≠ 0) (hβγ : β * γ ≠ 1) : IsEmpty (dim2A22Alg F α ≃ₙₐ[F] dim2A23Alg F β γ) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A22Alg hα) (deltaTrace_dim2A23Alg hβγ) (by simp)
/-- `A_{2,2}^α` (`α ≠ 0`) and `E₂` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A22_matEAlg_two {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    IsEmpty (dim2A22Alg F α ≃ₙₐ[F] matEAlg F 2) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A22Alg hα) (deltaTrace_matEAlg_two F) (by simp)
/-- `A_{2,2}^α` (`α ≠ 0`) and `I₂` (`iRoot² = -1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A22_matIAlg_two {F : Type*} [Field F] {α iRoot : F}
    (hα : α ≠ 0) (hi : iRoot ^ 2 = -1) : IsEmpty (dim2A22Alg F α ≃ₙₐ[F] matIAlg F 2 iRoot) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A22Alg hα) (deltaTrace_matIAlg_two hi) (by simp)
/-- `A_{2,3}^{α, β}` (`α * β ≠ 1`) and `E₂` are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A23_matEAlg_two {F : Type*} [Field F] {α β : F} (h : α * β ≠ 1) :
    IsEmpty (dim2A23Alg F α β ≃ₙₐ[F] matEAlg F 2) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A23Alg h) (deltaTrace_matEAlg_two F) (by simp)
/-- `A_{2,3}^{α, β}` (`α * β ≠ 1`) and `I₂` (`iRoot² = -1`) are non-isomorphic. -/
theorem isEmpty_algEquiv_dim2A23_matIAlg_two {F : Type*} [Field F] {α β iRoot : F}
    (h : α * β ≠ 1) (hi : iRoot ^ 2 = -1) :
    IsEmpty (dim2A23Alg F α β ≃ₙₐ[F] matIAlg F 2 iRoot) :=
  isEmpty_of_deltaTrace_eq (deltaTrace_dim2A23Alg h) (deltaTrace_matIAlg_two hi) (by simp)

/-- Explicit isomorphism `A_{2,2}^α ≃ₙₐ[R] A_{2,2}^{-α}` induced by `diag(-1, 1)`. -/
def dim2A22AlgNegEquiv (R : Type*) [CommRing R] (α : R) :
    dim2A22Alg R α ≃ₙₐ[R] dim2A22Alg R (-α) where
  toFun x i := if i = 0 then -x 0 else x 1; invFun y i := if i = 0 then -y 0 else y 1
  left_inv _ := (funext fun i ↦ by fin_cases i <;> simp)
  right_inv _ := (funext fun i ↦ by fin_cases i <;> simp)
  map_add' x y := funext fun i ↦ by
    change (if i = 0 then -(x + y) 0 else (x + y) 1) =
      (if i = 0 then -x 0 else x 1) + (if i = 0 then -y 0 else y 1)
    rw [colOfMatrix_add_apply, colOfMatrix_add_apply]
    fin_cases i
    · simp; ring
    · simp
  map_smul' r x := funext fun i ↦ by
    change (if i = 0 then -(r • x) 0 else (r • x) 1) = r * (if i = 0 then -x 0 else x 1)
    rw [colOfMatrix_smul_apply, colOfMatrix_smul_apply]; fin_cases i <;> simp
  map_mul' x y := funext fun i ↦ by
    change (if i = 0 then -(x * y) 0 else (x * y) 1) = ∑ j : Fin 2, dim2A22Matrix R (-α) i j *
      ((if j = 0 then -x 0 else x 1) * (if j = 0 then -y 0 else y 1))
    rw [colOfMatrix_mul_apply, colOfMatrix_mul_apply]; fin_cases i <;> simp [Fin.sum_univ_two]
@[simp, grind =] theorem dim2A22AlgNegEquiv_apply {R : Type*} [CommRing R] (α : R)
    (x : dim2A22Alg R α) (i : Fin 2) : dim2A22AlgNegEquiv R α x i = if i = 0 then -x 0 else x 1 :=
  (rfl)
@[simp, grind =] theorem dim2A22AlgNegEquiv_symm_apply {R : Type*} [CommRing R] (α : R)
    (y : dim2A22Alg R (-α)) (i : Fin 2) :
    (dim2A22AlgNegEquiv R α).symm y i = if i = 0 then -y 0 else y 1 := (rfl)

/-- Explicit isomorphism `A_{2,3}^{α, β} ≃ₙₐ[R] A_{2,3}^{β, α}` via basis swap. -/
def dim2A23AlgSwapEquiv (R : Type*) [CommRing R] (α β : R) :
    dim2A23Alg R α β ≃ₙₐ[R] dim2A23Alg R β α where
  toFun x i := x (Equiv.swap (0 : Fin 2) 1 i); invFun y i := y (Equiv.swap (0 : Fin 2) 1 i)
  left_inv _ := (funext fun i ↦ by fin_cases i <;> simp)
  right_inv _ := (funext fun i ↦ by fin_cases i <;> simp)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_mul' x y := funext fun i ↦ by
    change (x * y) (Equiv.swap (0 : Fin 2) 1 i) = ∑ j : Fin 2, dim2A23Matrix R β α i j *
      (x (Equiv.swap (0 : Fin 2) 1 j) * y (Equiv.swap (0 : Fin 2) 1 j))
    rw [colOfMatrix_mul_apply]; fin_cases i <;> (simp [Fin.sum_univ_two]; ring)
@[simp, grind =] theorem dim2A23AlgSwapEquiv_apply {R : Type*} [CommRing R] (α β : R)
    (x : dim2A23Alg R α β) (i : Fin 2) :
    dim2A23AlgSwapEquiv R α β x i = x (Equiv.swap (0 : Fin 2) 1 i) := (rfl)
@[simp, grind =] theorem dim2A23AlgSwapEquiv_symm_apply {R : Type*} [CommRing R] (α β : R)
    (y : dim2A23Alg R β α) (i : Fin 2) :
    (dim2A23AlgSwapEquiv R α β).symm y i = y (Equiv.swap (0 : Fin 2) 1 i) := (rfl)

private theorem perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have h2 (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1 <;> first
    | exact Or.inl ⟨h0, h1⟩ | exact Or.inr ⟨h0, h1⟩
    | exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
private theorem blockPermEquiv_symm_eq {τ : List CanonicalRankOneType}
    (σ : Equiv.Perm (Fin τ.length)) (hσ : ∀ k, τ.get (σ k) = τ.get k) (p q : BlockIdx τ)
    (h1 : σ.symm p.1 = q.1) (hdim : (τ.get q.1).dim = 1) : (blockPermEquiv σ hσ).symm p = q := by
  rcases p with ⟨kp, jp⟩; rcases q with ⟨kq, jq⟩; dsimp at h1 hdim
  have hfst : ((blockPermEquiv σ hσ).symm ⟨kp, jp⟩).1 = kq := by simp [h1]
  refine Sigma.ext hfst ((Fin.heq_ext_iff (by rw [hfst])).mpr ?_)
  have hdim' : (τ.get (σ.symm kp)).dim = 1 := h1 ▸ hdim
  have ha := congrArg Fin.val (fin_one_eq_zero hdim' ((blockPermEquiv σ hσ).symm ⟨kp, jp⟩).2)
  exact (by simpa using ha : ((blockPermEquiv σ hσ).symm ⟨kp, jp⟩).2.val = 0).trans
    (congrArg Fin.val (fin_one_eq_zero hdim jq)).symm

/-- Orbit characterization in `E(O₁, E₁)`: `dim2A22Matrix F α` and `dim2A22Matrix F α'` lie in the
same `G(O₁, E₁)`-orbit iff `α' = α ∨ α' = -α`. -/
theorem exists_traceGroup_dim2A22_iff {F : Type*} [Field F] (iRoot : F) (α α' : F) :
    (∃ g ∈ traceGroup F iRoot [.O 1, .E 1], traceAction g ((dim2A22Matrix F α).submatrix
      (blockIdxEquivFinTwo rfl rfl).symm (blockIdxEquivFinTwo rfl rfl).symm) =
      (dim2A22Matrix F α').submatrix (blockIdxEquivFinTwo rfl rfl).symm
        (blockIdxEquivFinTwo rfl rfl).symm) ↔ α' = α ∨ α' = -α := by
  let e := blockIdxEquivFinTwo (t₀ := .O 1) (t₁ := .E 1) rfl rfl
  refine ⟨fun ⟨_, hg, hact⟩ ↦ ?_, ?_⟩
  · rcases mem_traceGroup_iff.mp hg with ⟨d, hd, p, hp, rfl⟩
    rcases mem_blockPermSubgroup_iff.mp hp with ⟨σ, hσ, hpM⟩
    rcases perm_fin_two_cases σ with ⟨hσ0, hσ1⟩ | ⟨hσ0, _⟩
    · have hpe : blockPermEquiv σ hσ = 1 := Equiv.ext fun ⟨k, j⟩ ↦ (Equiv.eq_symm_apply _).mp
        (blockPermEquiv_symm_eq σ hσ ⟨k, j⟩ ⟨k, j⟩ (σ.symm_apply_eq.mpr
          (by fin_cases k <;> [exact hσ0.symm; exact hσ1.symm])) (by fin_cases k <;> rfl)).symm
      rw [show p = 1 from Units.ext (by rw [hpM, hpe, Matrix.permMatrix_one, Units.val_one]),
        mul_one] at hact
      obtain ⟨x₀, _, hx₀, _, rfl, _, hAut₁⟩ := eq_diagBlockGL_of_mem_blockDiagSubgroup rfl rfl hd
      have hx₁ := eq_one_of_isBlockAutMatrix_E1 hAut₁; subst hx₁
      have h10 := congrArg (fun N ↦ N (e 1) (e 0)) hact
      have h01 := congrArg (fun N ↦ N (e 0) (e 1)) hact
      rw [traceAction_diagBlockGL_e (t₀ := .O 1) (t₁ := .E 1) rfl rfl] at h10 h01
      have h10' : x₀ ^ 2 = 1 := by simpa [e, blockIdxEquivFinTwo] using h10
      have h01' : x₀⁻¹ * α = α' := by simpa [e, blockIdxEquivFinTwo] using h01
      rcases mul_eq_zero.mp (show (x₀ - 1) * (x₀ + 1) = 0 by linear_combination h10') with h1 | h1
      · exact Or.inl (by rw [sub_eq_zero.mp h1, inv_one, one_mul] at h01'; exact h01'.symm)
      · exact Or.inr (by
          rw [eq_neg_of_add_eq_zero_left h1, inv_neg, inv_one, neg_one_mul] at h01'
          exact h01'.symm)
    · have hbad := hσ 0; rw [hσ0] at hbad; exact nomatch hbad
  · rintro (rfl | rfl)
    · exact ⟨1, one_mem _, traceAction_one _⟩
    · have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      refine traceAction_diagBlockGL_submatrix rfl rfl hn1 one_ne_zero
        (isBlockAutMatrix_O1 iRoot hn1) (isBlockAutMatrix_E1 iRoot) fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp

/-- Orbit characterization in `E(E₁, E₁)`: `dim2A23Matrix F α β` and `dim2A23Matrix F α' β'` lie
in the same `G(E₁, E₁)`-orbit iff `(α', β') = (α, β) ∨ (α', β') = (β, α)`. -/
theorem exists_traceGroup_dim2A23_iff {F : Type*} [Field F] (iRoot : F) (α β α' β' : F) :
    (∃ g ∈ traceGroup F iRoot [.E 1, .E 1], traceAction g ((dim2A23Matrix F α β).submatrix
      (blockIdxEquivFinTwo rfl rfl).symm (blockIdxEquivFinTwo rfl rfl).symm) =
      (dim2A23Matrix F α' β').submatrix (blockIdxEquivFinTwo rfl rfl).symm
        (blockIdxEquivFinTwo rfl rfl).symm) ↔ (α' = α ∧ β' = β) ∨ (α' = β ∧ β' = α) := by
  let e := blockIdxEquivFinTwo (t₀ := .E 1) (t₁ := .E 1) rfl rfl
  let B := (dim2A23Matrix F α β).submatrix e.symm e.symm
  refine ⟨fun ⟨_, hg, hact⟩ ↦ ?_, ?_⟩
  · rcases mem_traceGroup_iff.mp hg with ⟨d, hd, p, hp, rfl⟩
    obtain ⟨x₀, x₁, hx₀, hx₁, rfl, h₀, h₁⟩ := eq_diagBlockGL_of_mem_blockDiagSubgroup rfl rfl hd
    have h0' := eq_one_of_isBlockAutMatrix_E1 h₀; have h1' := eq_one_of_isBlockAutMatrix_E1 h₁
    subst h0' h1'
    have hd1 : diagBlockGL (t₀ := .E 1) (t₁ := .E 1) hx₀ hx₁ = 1 := Units.ext (by
      ext r s; by_cases hrs : r = s <;> simp [diagBlockGL, hrs])
    rw [hd1, one_mul] at hact
    rcases mem_blockPermSubgroup_iff.mp hp with ⟨σ, hσ, hpM⟩
    rw [(traceAction_permMatrix_eq_conj (blockPermEquiv σ hσ) hpM B).2] at hact
    have h01 := congrArg (fun N ↦ N (e 0) (e 1)) hact
    have h10 := congrArg (fun N ↦ N (e 1) (e 0)) hact
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply] at h01 h10
    rcases perm_fin_two_cases σ.symm with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ <;>
      [rw [blockPermEquiv_symm_eq σ hσ (e 0) (e 0) hs0 rfl,
        blockPermEquiv_symm_eq σ hσ (e 1) (e 1) hs1 rfl] at h01 h10;
       rw [blockPermEquiv_symm_eq σ hσ (e 0) (e 1) hs0 rfl,
        blockPermEquiv_symm_eq σ hσ (e 1) (e 0) hs1 rfl] at h01 h10] <;>
    · simp only [B, Matrix.submatrix_apply, e.symm_apply_apply, dim2A23Matrix_apply,
        Fin.zero_ne_one, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h01 h10
      first | exact Or.inl ⟨h01.symm, h10.symm⟩ | exact Or.inr ⟨h01.symm, h10.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, one_mem _, traceAction_one _⟩
    · let σ : Equiv.Perm (Fin ([CanonicalRankOneType.E 1, .E 1].length)) := Equiv.swap 0 1
      have hσ : ∀ k, ([.E 1, .E 1] : List CanonicalRankOneType).get (σ k) =
          ([.E 1, .E 1] : List CanonicalRankOneType).get k := fun k ↦ by fin_cases k <;> rfl
      let π := blockPermEquiv σ hσ
      refine ⟨⟨π.permMatrix F, (π⁻¹).permMatrix F,
          by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
          by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩,
        blockPermSubgroup_le_traceGroup F iRoot [.E 1, .E 1]
          (mem_blockPermSubgroup_iff.mpr ⟨σ, hσ, rfl⟩), ?_⟩
      rw [(traceAction_permMatrix_eq_conj π rfl B).2]
      refine ext_blockIdx_finTwo rfl rfl fun i j ↦ ?_
      have hp0 : π.symm (e 0) = e 1 := blockPermEquiv_symm_eq σ hσ (e 0) (e 1) (by decide) rfl
      have hp1 : π.symm (e 1) = e 0 := blockPermEquiv_symm_eq σ hσ (e 1) (e 0) (by decide) rfl
      fin_cases i <;> fin_cases j <;> simp [B, hp0, hp1, e]

private theorem nonempty_algEquiv_submatrix_iff {F : Type*} [Field F]
    {t₀ t₁ : CanonicalRankOneType} (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (hv₀ : t₀.IsValid)
    (hv₁ : t₁.IsValid) {iRoot : F} (hi : iRoot ^ 2 = -1) {M M' : Matrix (Fin 2) (Fin 2) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁]
      (M.submatrix (blockIdxEquivFinTwo h₀ h₁).symm (blockIdxEquivFinTwo h₀ h₁).symm))
    (hM' : IsBlockTraceMatrix F iRoot [t₀, t₁]
      (M'.submatrix (blockIdxEquivFinTwo h₀ h₁).symm (blockIdxEquivFinTwo h₀ h₁).symm)) :
    Nonempty (colOfMatrix M ≃ₙₐ[F] colOfMatrix M') ↔ ∃ g ∈ traceGroup F iRoot [t₀, t₁],
      traceAction g (M.submatrix (blockIdxEquivFinTwo h₀ h₁).symm
        (blockIdxEquivFinTwo h₀ h₁).symm) = M'.submatrix (blockIdxEquivFinTwo h₀ h₁).symm
          (blockIdxEquivFinTwo h₀ h₁).symm := by
  let e := (blockIdxEquivFinTwo h₀ h₁).symm
  rw [← equiv_colOfMatrix_iff_exists_traceGroup hi (fun _ ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption) hM hM']
  exact ⟨fun ⟨φ⟩ ↦ ⟨(colOfMatrixSubmatrixEquiv e _).trans
      (φ.trans (colOfMatrixSubmatrixEquiv e _).symm)⟩,
    fun ⟨ψ⟩ ↦ ⟨(colOfMatrixSubmatrixEquiv e _).symm.trans
      (ψ.trans (colOfMatrixSubmatrixEquiv e _))⟩⟩

/-- Exact isomorphism criterion in `A_{2,2}^α` (`α, α' ≠ 0`):
`A_{2,2}^α ≅ A_{2,2}^{α'}` iff `α' = α` or `α' = -α`. -/
theorem nonempty_algEquiv_dim2A22_iff {F : Type*} [Field F] [IsAlgClosed F] {α α' : F}
    (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Nonempty (dim2A22Alg F α ≃ₙₐ[F] dim2A22Alg F α') ↔ α' = α ∨ α' = -α :=
  let ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  (nonempty_algEquiv_submatrix_iff rfl rfl (by simp) (by simp) hi
    (isBlockTraceMatrix_finTwo_submatrix iRoot rfl rfl (by simp) (by simp) (by simp [hα.symm]))
    (isBlockTraceMatrix_finTwo_submatrix iRoot rfl rfl (by simp) (by simp) (by simp [hα'.symm]))
    ).trans (exists_traceGroup_dim2A22_iff iRoot α α')

/-- Exact isomorphism criterion in `A_{2,3}^{α, β}` (`α * β ≠ 1`, `α' * β' ≠ 1`):
`A_{2,3}^{α, β} ≅ A_{2,3}^{α', β'}` iff `(α', β') = (α, β)` or `(α', β') = (β, α)`. -/
theorem nonempty_algEquiv_dim2A23_iff {F : Type*} [Field F] [IsAlgClosed F] {α β α' β' : F}
    (h : α * β ≠ 1) (h' : α' * β' ≠ 1) :
    Nonempty (dim2A23Alg F α β ≃ₙₐ[F] dim2A23Alg F α' β') ↔
      (α' = α ∧ β' = β) ∨ (α' = β ∧ β' = α) :=
  let ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  (nonempty_algEquiv_submatrix_iff rfl rfl (by simp) (by simp) hi
    (isBlockTraceMatrix_finTwo_submatrix iRoot rfl rfl (by simp) (by simp) (by simpa using h.symm))
    (isBlockTraceMatrix_finTwo_submatrix iRoot rfl rfl (by simp) (by simp) (by simpa using h'.symm))
    ).trans (exists_traceGroup_dim2A23_iff iRoot α β α' β')

/-- Disproof of the literal uniqueness and basis-permutation claim on line 916 over every field
of characteristic `≠ 2`. -/
theorem dim2_a22_non_perm_equiv_of_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (1 : F) ≠ -1 ∧ Nonempty (dim2A22Alg F 1 ≃ₙₐ[F] dim2A22Alg F (-1)) ∧
      ∀ (φ : dim2A22Alg F 1 ≃ₙₐ[F] dim2A22Alg F (-1)) (π : Equiv.Perm (Fin 2)),
        ¬ ∀ i : Fin 2, φ (colStdBasis (dim2A22Matrix F 1) i) =
          colStdBasis (dim2A22Matrix F (-1)) (π i) := by
  have h1ne : (1 : F) ≠ -1 := fun h ↦ hchar (neg_one_eq_one_iff.mp h.symm)
  refine ⟨h1ne, ⟨dim2A22AlgNegEquiv F 1⟩, fun φ π hπ ↦ ?_⟩
  let b := colStdBasis (dim2A22Matrix F 1)
  rcases perm_fin_two_cases π with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hsq1 : b 1 * b 1 = b 0 + b 1 := funext fun k ↦ by
      rw [colStdBasis_mul_self_apply, colOfMatrix_add_apply, colStdBasis_apply, colStdBasis_apply]
      fin_cases k <;> simp
    have hc0 := congrFun (congrArg φ hsq1) 0
    rw [map_mul φ, map_add φ, hπ 0, hπ 1, h0, h1, colOfMatrix_add_apply,
      colStdBasis_mul_self_apply, colStdBasis_apply, colStdBasis_apply] at hc0
    simp only [dim2A22Matrix_apply, ↓reduceIte, Fin.zero_ne_one, add_zero] at hc0
    exact h1ne hc0.symm
  · have hsq0 : b 0 * b 0 = b 1 := funext fun k ↦ by
      rw [colStdBasis_mul_self_apply, colStdBasis_apply]; fin_cases k <;> simp
    have hc1 := congrFun (congrArg φ hsq0) 1
    rw [map_mul φ, hπ 0, hπ 1, h0, h1, colStdBasis_mul_self_apply, colStdBasis_apply] at hc1
    simp only [dim2A22Matrix_apply, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hc1
    exact one_ne_zero hc1

/-- Formal disproof of the literal clause on line 916 of `arXiv:2303.00862v1` over the
algebraically closed characteristic-zero field `AlgebraicClosure ℚ`. -/
theorem dim2_a22_literal_L916_false :
    let F := AlgebraicClosure ℚ
    IsAlgClosed F ∧ CharZero F ∧ (1 : F) ≠ -1 ∧
      Nonempty (dim2A22Alg F 1 ≃ₙₐ[F] dim2A22Alg F (-1)) ∧
      ∀ (φ : dim2A22Alg F 1 ≃ₙₐ[F] dim2A22Alg F (-1)) (π : Equiv.Perm (Fin 2)),
        ¬ ∀ i : Fin 2, φ (colStdBasis (dim2A22Matrix F 1) i) =
          colStdBasis (dim2A22Matrix F (-1)) (π i) := by
  let F := AlgebraicClosure ℚ
  exact ⟨inferInstance, inferInstance,
    dim2_a22_non_perm_equiv_of_ne_two (by rw [ringChar.eq_zero]; decide)⟩

end Papers.arxiv_2303_00862
