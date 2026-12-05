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
public import Papers.arxiv_2303_00862.Dim2Classification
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
# Classification of 3-Dimensional Evolution Algebras with `δ(A) = (1, 1, 1)`

Formalization of Section 4.1 (`arXiv:2303.00862v1`, lines 950–1145 and 1446–1505): the seven
canonical families `A_{3,1}`–`A_{3,7}`, their exact parameter validity conditions and `Δ`-trace /
`δ`-index invariants, orbit reductions in `E(O₁, O₁, O₁)`, `E(O₁, O₁, E₁)`, `E(O₁, E₁, E₁)`, and
`E(E₁, E₁, E₁)`, family separation and `A_{3,7}` permutation-conjugacy theorems, and a formal
disproof of the literal basis-permutation clause on line 1505, all under standard Lean axioms.

## Source correspondence & errata
- `main.tex` (`arXiv:2303.00862v1`, Section 4.1, lines 950–1145 and
  Theorem on lines 1446–1505).
- `arXiv:2303.00862v1` (line 1505) asserts that the only isomorphisms among `δ(A) = (1, 1, 1)`
  representatives are basis permutations; however, `diag(-1, 1, 1) ∈ G_D(O₁, E₁, E₁)` yields
  `A_{3,6}^{α, β, γ, ε, ζ} ≅ A_{3,6}^{-α, -β, γ, ε, ζ}`, refuting line 1505 whenever
  `ringChar F ≠ 2` (`dim3_a36_non_perm_equiv_of_ne_two`, `dim3_case111_literal_L1505_false`).
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. Reindexing helpers for `BlockIdx [t₀, t₁, t₂]` and pairwise column independence -/

/-- Canonical equivalence `Fin 3 ≃ BlockIdx [t₀, t₁, t₂]` when all three tags have dim `1`. -/
def blockIdxEquivFinThree {t₀ t₁ t₂ : CanonicalRankOneType} (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1)
    (h₂ : t₂.dim = 1) : Fin 3 ≃ BlockIdx [t₀, t₁, t₂] where
  toFun i := ⟨⟨i.val, i.isLt⟩, ⟨0, by fin_cases i <;> simp [h₀, h₁, h₂]⟩⟩
  invFun p := ⟨p.1.val, p.1.isLt⟩; left_inv _ := Fin.ext rfl
  right_inv := fun ⟨k, j⟩ ↦ Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (Eq.symm
    (by have hk := j.isLt; fin_cases k <;> simp [h₀, h₁, h₂] at hk <;> omega)))
@[simp, grind =] theorem blockIdxEquivFinThree_fst_val {t₀ t₁ t₂ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (h₂ : t₂.dim = 1) (i : Fin 3) :
    (blockIdxEquivFinThree h₀ h₁ h₂ i).1.val = i.val := (rfl)
@[simp, grind =] theorem blockIdxEquivFinThree_symm_apply {t₀ t₁ t₂ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (h₂ : t₂.dim = 1) (p : BlockIdx [t₀, t₁, t₂]) :
    (blockIdxEquivFinThree h₀ h₁ h₂).symm p = ⟨p.1.val, p.1.isLt⟩ := (rfl)

private abbrev dO : (CanonicalRankOneType.O 1).dim = 1 := CanonicalRankOneType.dim_O 1
private abbrev dE : (CanonicalRankOneType.E 1).dim = 1 := CanonicalRankOneType.dim_E 1

/-- Reindexing `Fin 3 ≃ BlockIdx [.O 1, .O 1, .O 1]`. -/
abbrev blockIdxOOO : Fin 3 ≃ BlockIdx [.O 1, .O 1, .O 1] :=
  blockIdxEquivFinThree (CanonicalRankOneType.dim_O 1) (CanonicalRankOneType.dim_O 1)
    (CanonicalRankOneType.dim_O 1)
/-- Reindexing `Fin 3 ≃ BlockIdx [.O 1, .O 1, .E 1]`. -/
abbrev blockIdxOOE : Fin 3 ≃ BlockIdx [.O 1, .O 1, .E 1] :=
  blockIdxEquivFinThree (CanonicalRankOneType.dim_O 1) (CanonicalRankOneType.dim_O 1)
    (CanonicalRankOneType.dim_E 1)
/-- Reindexing `Fin 3 ≃ BlockIdx [.O 1, .E 1, .E 1]`. -/
abbrev blockIdxOEE : Fin 3 ≃ BlockIdx [.O 1, .E 1, .E 1] :=
  blockIdxEquivFinThree (CanonicalRankOneType.dim_O 1) (CanonicalRankOneType.dim_E 1)
    (CanonicalRankOneType.dim_E 1)
/-- Reindexing `Fin 3 ≃ BlockIdx [.E 1, .E 1, .E 1]`. -/
abbrev blockIdxEEE : Fin 3 ≃ BlockIdx [.E 1, .E 1, .E 1] :=
  blockIdxEquivFinThree (CanonicalRankOneType.dim_E 1) (CanonicalRankOneType.dim_E 1)
    (CanonicalRankOneType.dim_E 1)

private theorem fin_one_eq_zero' {n : ℕ} (hn : n = 1) (i : Fin n) : i = ⟨0, by omega⟩ :=
  Fin.ext (by have := i.isLt; omega)
private theorem ext_blockIdx_finThree {F : Type*} {t₀ t₁ t₂ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (h₂ : t₂.dim = 1)
    {M N : Matrix (BlockIdx [t₀, t₁, t₂]) (BlockIdx [t₀, t₁, t₂]) F}
    (h : ∀ i j : Fin 3,
      M (blockIdxEquivFinThree h₀ h₁ h₂ i) (blockIdxEquivFinThree h₀ h₁ h₂ j) =
        N (blockIdxEquivFinThree h₀ h₁ h₂ i) (blockIdxEquivFinThree h₀ h₁ h₂ j)) : M = N := by
  ext p q; rw [← (blockIdxEquivFinThree h₀ h₁ h₂).apply_symm_apply p,
    ← (blockIdxEquivFinThree h₀ h₁ h₂).apply_symm_apply q]; exact h _ _
private theorem blockIdx_eq_equiv_finThree {t₀ t₁ t₂ : CanonicalRankOneType}
    (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (h₂ : t₂.dim = 1) (p : BlockIdx [t₀, t₁, t₂]) :
    p = blockIdxEquivFinThree h₀ h₁ h₂ ⟨p.1.val, p.1.isLt⟩ :=
  ((blockIdxEquivFinThree h₀ h₁ h₂).apply_symm_apply p).symm
private theorem colStdBasis_mul_self_eq_sum {F : Type*} [Field F]
    (M : Matrix (Fin 3) (Fin 3) F) (j : Fin 3) :
    colStdBasis M j * colStdBasis M j = ∑ r : Fin 3, M r j • colStdBasis M r := by
  funext r; rw [colStdBasis_mul_self_apply, colOfMatrix_sum_apply, Finset.sum_eq_single r]
  · simp [colOfMatrix_smul_apply, colStdBasis_apply]
  · intro s _ hsr; simp [colOfMatrix_smul_apply, colStdBasis_apply, hsr.symm]
  · intro hr; exact (hr (Finset.mem_univ r)).elim
private theorem finrank_span_pair_map' {F A B : Type*} [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (φ : A ≃ₙₐ[F] B) (x y : A) :
    Module.finrank F (Submodule.span F {φ x, φ y}) =
      Module.finrank F (Submodule.span F {x, y}) := by
  let e := NonAssocAlgebra.toLinearEquiv φ
  rw [← show (Submodule.span F {x, y}).map e.toLinearMap = Submodule.span F {φ x, φ y} by
    rw [Submodule.map_span, Set.image_pair]; rfl,
    (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]

private theorem finrank_span_mul_self_fin_three_iff {F : Type*} [Field F]
    (M : Matrix (Fin 3) (Fin 3) F) (a b : Fin 3) :
    Module.finrank F (Submodule.span F
      {colStdBasis M a * colStdBasis M a, colStdBasis M b * colStdBasis M b}) = 2 ↔
      M 0 a * M 1 b ≠ M 0 b * M 1 a ∨ M 0 a * M 2 b ≠ M 0 b * M 2 a ∨
        M 1 a * M 2 b ≠ M 1 b * M 2 a := by
  let va := colStdBasis M a * colStdBasis M a; let vb := colStdBasis M b * colStdBasis M b
  have hva (k : Fin 3) : va k = M k a := colStdBasis_mul_self_apply M a k
  have hvb (k : Fin 3) : vb k = M k b := colStdBasis_mul_self_apply M b k
  refine ⟨fun hdim ↦ ?_, fun hmin ↦ ?_⟩
  · by_contra! hall; rcases hall with ⟨h01, h02, h12⟩
    have hle {w : colOfMatrix M} (h0 : va ∈ Submodule.span F {w})
        (h1 : vb ∈ Submodule.span F {w}) : False := by
      have hm := Submodule.finrank_mono (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h0, h1⟩))
      have hw : Module.finrank F (Submodule.span F {w}) ≤ 1 := Or.elim (eq_or_ne w 0)
        (fun h ↦ by rw [h, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1)
        fun h ↦ (finrank_span_singleton h).le
      change Module.finrank F (Submodule.span F {va, vb}) = 2 at hdim; omega
    rcases eq_or_ne va 0 with hva0 | hva0
    · exact hle (hva0 ▸ Submodule.zero_mem _) (Submodule.mem_span_singleton_self _)
    · obtain ⟨r, hr⟩ : ∃ r : Fin 3, M r a ≠ 0 := by
        by_contra! h; exact hva0 (funext fun k ↦ (hva k).trans (h k))
      have hsmul : M r a • vb = M r b • va := funext fun k ↦ by
        simp only [colOfMatrix_smul_apply, hva, hvb]; fin_cases r <;> fin_cases k <;> dsimp <;>
          [ring; linear_combination h01; linear_combination h02; linear_combination -h01; ring;
           linear_combination h12; linear_combination -h02; linear_combination -h12; ring]
      exact hle (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton.mpr
        ⟨(M r a)⁻¹ * M r b, by rw [mul_smul, ← hsmul, inv_smul_smul₀ hr]⟩)
  · have hli_of (r₁ r₂ : Fin 3) (hdet : M r₁ a * M r₂ b ≠ M r₁ b * M r₂ a) :
        LinearIndependent F ![va, vb] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h1 := congrFun hg r₁; have h2 := congrFun hg r₂; have hd := sub_ne_zero.mpr hdet
      simp only [Fin.sum_univ_two, colOfMatrix_add_apply, colOfMatrix_smul_apply,
        colOfMatrix_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hva, hvb] at h1 h2
      fin_cases i <;> exact (mul_eq_zero.mp (by first
        | exact show g 0 * (M r₁ a * M r₂ b - M r₁ b * M r₂ a) = 0 by
            linear_combination M r₂ b * h1 - M r₁ b * h2
        | exact show g 1 * (M r₁ a * M r₂ b - M r₁ b * M r₂ a) = 0 by
            linear_combination M r₁ a * h2 - M r₂ a * h1)).resolve_right hd
    have hli : LinearIndependent F ![va, vb] := by
      rcases hmin with h | h | h <;> [exact hli_of 0 1 h; exact hli_of 0 2 h; exact hli_of 1 2 h]
    rw [← show Set.range ![va, vb] = {va, vb} by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm],
      finrank_span_eq_card hli, Fintype.card_fin]

private theorem isBlockTraceMatrix_finThree_submatrix_iff {F : Type*} [Field F] (iRoot : F)
    {t₀ t₁ t₂ : CanonicalRankOneType} (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (h₂ : t₂.dim = 1)
    (M : Matrix (Fin 3) (Fin 3) F) :
    IsBlockTraceMatrix F iRoot [t₀, t₁, t₂]
      (M.submatrix (blockIdxEquivFinThree h₀ h₁ h₂).symm
        (blockIdxEquivFinThree h₀ h₁ h₂).symm) ↔
      M 0 0 = t₀.toMatrix F iRoot ⟨0, by simp [h₀]⟩ ⟨0, by simp [h₀]⟩ ∧
      M 1 1 = t₁.toMatrix F iRoot ⟨0, by simp [h₁]⟩ ⟨0, by simp [h₁]⟩ ∧
      M 2 2 = t₂.toMatrix F iRoot ⟨0, by simp [h₂]⟩ ⟨0, by simp [h₂]⟩ ∧
      (M 0 0 * M 1 1 ≠ M 0 1 * M 1 0 ∨ M 0 0 * M 2 1 ≠ M 0 1 * M 2 0 ∨
        M 1 0 * M 2 1 ≠ M 1 1 * M 2 0) ∧
      (M 0 0 * M 1 2 ≠ M 0 2 * M 1 0 ∨ M 0 0 * M 2 2 ≠ M 0 2 * M 2 0 ∨
        M 1 0 * M 2 2 ≠ M 1 2 * M 2 0) ∧
      (M 0 1 * M 1 2 ≠ M 0 2 * M 1 1 ∨ M 0 1 * M 2 2 ≠ M 0 2 * M 2 1 ∨
        M 1 1 * M 2 2 ≠ M 1 2 * M 2 1) := by
  let e := blockIdxEquivFinThree h₀ h₁ h₂; let φ := colOfMatrixSubmatrixEquiv e.symm M
  have hspan (a b : Fin 3) :
      Module.finrank F (Submodule.span F
        {colStdBasis (M.submatrix e.symm e.symm) (e a) *
          colStdBasis (M.submatrix e.symm e.symm) (e a),
         colStdBasis (M.submatrix e.symm e.symm) (e b) *
          colStdBasis (M.submatrix e.symm e.symm) (e b)}) = 2 ↔
      M 0 a * M 1 b ≠ M 0 b * M 1 a ∨ M 0 a * M 2 b ≠ M 0 b * M 2 a ∨
        M 1 a * M 2 b ≠ M 1 b * M 2 a := by
    rw [← finrank_span_pair_map' φ, map_mul φ, map_mul φ, colOfMatrixSubmatrixEquiv_basis,
      colOfMatrixSubmatrixEquiv_basis, e.symm_apply_apply, e.symm_apply_apply]
    exact finrank_span_mul_self_fin_three_iff M a b
  refine ⟨fun hM ↦ ?_, fun ⟨hd0, hd1, hd2, h01, h02, h12⟩ ↦ ?_⟩
  · rcases isBlockTraceMatrix_iff.mp hM with ⟨hdiag, _, _, hspan2⟩
    exact ⟨hdiag 0 _ _, hdiag 1 _ _, hdiag 2 _ _,
      (hspan 0 1).mp (hspan2 0 1 (Fin.ne_of_val_ne (by simp)) _ _),
      (hspan 0 2).mp (hspan2 0 2 (Fin.ne_of_val_ne (by simp)) _ _),
      (hspan 1 2).mp (hspan2 1 2 (Fin.ne_of_val_ne (by simp)) _ _)⟩
  · have hnd : NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) :=
      (isNonDegenerate_colOfMatrix_iff M).mpr fun j ↦ by
        by_contra! hall; have := hall 0; have := hall 1; have := hall 2
        fin_cases j <;> [rcases h01 with h | h | h; rcases h01 with h | h | h;
          rcases h02 with h | h | h] <;> exact h (by simp_all)
    refine isBlockTraceMatrix_iff.mpr ⟨fun k i j ↦ ?_, hasRepeatedBlockCols_iff.mpr
      fun _ k j₁ j₂ ↦ ?_, (NonAssocAlgebra.isNonDegenerate_congr φ).mpr hnd,
      fun k₁ k₂ hk j₁ j₂ ↦ ?_⟩
    · fin_cases k <;> rw [fin_one_eq_zero' (by assumption) i,
        fin_one_eq_zero' (by assumption) j] <;> assumption
    · fin_cases k <;> rw [fin_one_eq_zero' (by assumption) j₁,
        fin_one_eq_zero' (by assumption) j₂]
    · rw [blockIdx_eq_equiv_finThree h₀ h₁ h₂ ⟨k₁, j₁⟩,
        blockIdx_eq_equiv_finThree h₀ h₁ h₂ ⟨k₂, j₂⟩]
      fin_cases k₁ <;> fin_cases k₂ <;> first
        | exact (hk rfl).elim | exact (hspan 0 1).mpr h01 | exact (hspan 0 2).mpr h02
        | exact (hspan 1 2).mpr h12 | (rw [Set.pair_comm]; exact (hspan 0 1).mpr h01)
        | (rw [Set.pair_comm]; exact (hspan 0 2).mpr h02)
        | (rw [Set.pair_comm]; exact (hspan 1 2).mpr h12)

private theorem deltaTrace_finThree_of_isBlockTraceMatrix {F : Type*} [Field F]
    {t₀ t₁ t₂ : CanonicalRankOneType} (h₀ : t₀ = .O 1 ∨ t₀ = .E 1) (h₁ : t₁ = .O 1 ∨ t₁ = .E 1)
    (h₂ : t₂ = .O 1 ∨ t₂ = .E 1) (hsort : [t₀, t₁, t₂].Pairwise rankOneTypeGE)
    (hd0 : t₀.dim = 1) (hd1 : t₁.dim = 1) (hd2 : t₂.dim = 1) {M : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F 0 [t₀, t₁, t₂]
      (M.submatrix (blockIdxEquivFinThree hd0 hd1 hd2).symm
        (blockIdxEquivFinThree hd0 hd1 hd2).symm)) :
    deltaTrace F (colOfMatrix M) = [t₀, t₁, t₂] := by
  have hE := isStandardDecomp_blockSubmodule (fun _ ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      [rcases h₀ with rfl | rfl; rcases h₁ with rfl | rfl; rcases h₂ with rfl | rfl] <;> simp) hM
  have htag_k (k : Fin 3) :
      canonicalRankOneType F (AssocAlg hE.isInternal k) = ([t₀, t₁, t₂] : List _).get k :=
    (canonicalRankOneType_congr
      (assocAlgEquivBlockToAlg (isBlockTraceMatrix_iff.mp hM).1 k)).trans
      (by fin_cases k <;>
        [rcases h₀ with rfl | rfl; rcases h₁ with rfl | rfl; rcases h₂ with rfl | rfl] <;> first
        | exact canonicalRankOneType_matZeroAlg F 1
        | exact canonicalRankOneType_matEAlg F (by decide))
  rw [← deltaTrace_congr (colOfMatrixSubmatrixEquiv (blockIdxEquivFinThree hd0 hd1 hd2).symm M),
    deltaTrace_eq_decompDeltaTrace (isEvolutionAlgebra_colOfMatrix _)
      (isBlockTraceMatrix_iff.mp hM).2.2.1 hE]
  have hperm : (decompDeltaTrace F hE.isInternal).Perm [t₀, t₁, t₂] := Multiset.coe_eq_coe.mp (by
    rw [decompDeltaTrace_def, Multiset.sort_eq]
    exact congrArg Multiset.ofList (by simp [List.ofFn_succ, htag_k]))
  exact hperm.eq_of_pairwise' (decompDeltaTrace_sorted F hE.isInternal) hsort

private theorem monomial_equiv_of_algEquiv_finThree {F : Type*} [Field F]
    {t₀ t₁ t₂ s₀ s₁ s₂ : CanonicalRankOneType}
    (ht₀ : t₀.dim = 1) (ht₁ : t₁.dim = 1) (ht₂ : t₂.dim = 1)
    (hs₀ : s₀.dim = 1) (hs₁ : s₁.dim = 1) (hs₂ : s₂.dim = 1)
    (hvt : ∀ t ∈ [t₀, t₁, t₂], t.IsValid) (hvs : ∀ s ∈ [s₀, s₁, s₂], s.IsValid)
    {M M' : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F 0 [t₀, t₁, t₂]
      (M.submatrix (blockIdxEquivFinThree ht₀ ht₁ ht₂).symm
        (blockIdxEquivFinThree ht₀ ht₁ ht₂).symm))
    (hM' : IsBlockTraceMatrix F 0 [s₀, s₁, s₂]
      (M'.submatrix (blockIdxEquivFinThree hs₀ hs₁ hs₂).symm
        (blockIdxEquivFinThree hs₀ hs₁ hs₂).symm))
    (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M') :
    ∃ (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → F), (∀ k : Fin 3, c k ≠ 0) ∧
      ∀ i j : Fin 3, c i * M i j = (c j) ^ 2 * M' (σ i) (σ j) := by
  let ψM := colOfMatrixSubmatrixEquiv (blockIdxEquivFinThree ht₀ ht₁ ht₂).symm M
  let ψM' := colOfMatrixSubmatrixEquiv (blockIdxEquivFinThree hs₀ hs₁ hs₂).symm M'
  have hE_span {u₀ u₁ u₂ : CanonicalRankOneType} (hu₀ : u₀.dim = 1) (hu₁ : u₁.dim = 1)
      (hu₂ : u₂.dim = 1) (N : Matrix (Fin 3) (Fin 3) F) (k : Fin 3) :
      let eu := blockIdxEquivFinThree hu₀ hu₁ hu₂
      (blockSubmodule (N.submatrix eu.symm eu.symm) k).map
        (NonAssocAlgebra.toLinearEquiv (colOfMatrixSubmatrixEquiv eu.symm N)).toLinearMap =
        Submodule.span F {colStdBasis N k} := by
    intro eu; rw [blockSubmodule_def, Submodule.map_span]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨colStdBasis (N.submatrix eu.symm eu.symm) (eu k), ⟨(eu k).2, rfl⟩,
      (colOfMatrixSubmatrixEquiv_basis eu.symm N (eu k)).trans (by rw [eu.symm_apply_apply, hx])⟩⟩
    rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    change colOfMatrixSubmatrixEquiv eu.symm N (colStdBasis _ ⟨k, j⟩) = colStdBasis N k
    rw [blockIdx_eq_equiv_finThree hu₀ hu₁ hu₂ ⟨k, j⟩, colOfMatrixSubmatrixEquiv_basis,
      eu.symm_apply_apply]
  have hnd' : NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M') :=
    (NonAssocAlgebra.isNonDegenerate_congr ψM').mp (isBlockTraceMatrix_iff.mp hM').2.2.1
  obtain ⟨σ, hσ⟩ := isStandardDecomp_unique (isEvolutionAlgebra_colOfMatrix M') hnd'
    (isStandardDecomp_map (isStandardDecomp_map (isStandardDecomp_blockSubmodule hvt hM) ψM) φ)
    (isStandardDecomp_map (isStandardDecomp_blockSubmodule hvs hM') ψM')
  have hex : ∀ k : Fin 3, ∃ c : F, c • colStdBasis M' (σ k) = φ (colStdBasis M k) := fun k ↦
    Submodule.mem_span_singleton.mp (by
      rw [← hE_span hs₀ hs₁ hs₂ M' (σ k), ← hσ k]
      exact Submodule.mem_map_of_mem (by
        rw [hE_span ht₀ ht₁ ht₂ M k]; exact Submodule.mem_span_singleton_self _))
  choose c hc using hex
  have hc_ne : ∀ k : Fin 3, c k ≠ 0 := fun k h0 ↦ by
    have h1 := hc k; rw [h0, zero_smul] at h1
    exact (colStdBasis M).ne_zero k (φ.injective (h1.symm.trans (map_zero φ).symm))
  refine ⟨σ, c, hc_ne, fun i j ↦ ?_⟩
  have h1 := congrFun (map_mul φ (colStdBasis M j) (colStdBasis M j)) (σ i)
  rw [colStdBasis_mul_self_eq_sum, map_sum, colOfMatrix_sum_apply, Finset.sum_eq_single i] at h1
  · rw [map_smul, colOfMatrix_smul_apply, ← hc i, ← hc j, smul_mul_assoc, mul_smul_comm,
      smul_smul, colOfMatrix_smul_apply, colOfMatrix_smul_apply, colStdBasis_apply,
      colStdBasis_mul_self_apply, ← sq] at h1
    simpa [mul_comm] using h1
  · intro r _ hri
    rw [map_smul, colOfMatrix_smul_apply, ← hc r, colOfMatrix_smul_apply, colStdBasis_apply]
    simp [σ.injective.ne hri.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### 2. The seven canonical families `A_{3,1}`–`A_{3,7}` and their invariants -/

private def mat3Of {R : Type*} (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then a₀₀ else if j = 1 then a₀₁ else a₀₂)
    else if i = 1 then (if j = 0 then a₁₀ else if j = 1 then a₁₁ else a₁₂)
    else (if j = 0 then a₂₀ else if j = 1 then a₂₁ else a₂₂)

/-- Structure matrix `[[0, 1, α], [β, 0, 1], [1, γ, 0]]` of `A_{3,1}^{α, β, γ}`. -/
def dim3A31Matrix (R : Type*) [Zero R] [One R] (α β γ : R) : Matrix (Fin 3) (Fin 3) R :=
  mat3Of 0 1 α β 0 1 1 γ 0
theorem dim3A31Matrix_def (R : Type*) [Zero R] [One R] (α β γ : R) : dim3A31Matrix R α β γ =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 0 then 0 else if j = 1 then 1 else α)
      else if i = 1 then (if j = 0 then β else if j = 1 then 0 else 1)
      else (if j = 0 then 1 else if j = 1 then γ else 0) := (rfl)
@[simp, grind =] theorem dim3A31Matrix_apply {R : Type*} [Zero R] [One R] (α β γ : R)
    (i j : Fin 3) : dim3A31Matrix R α β γ i j =
      if i = 0 then (if j = 0 then 0 else if j = 1 then 1 else α)
      else if i = 1 then (if j = 0 then β else if j = 1 then 0 else 1)
      else (if j = 0 then 1 else if j = 1 then γ else 0) := (rfl)
/-- The canonical 3-dimensional evolution algebra `A_{3,1}^{α, β, γ}`. -/
abbrev dim3A31Alg (R : Type*) [Zero R] [One R] (α β γ : R) : Type _ :=
  colOfMatrix (dim3A31Matrix R α β γ)

/-- Structure matrix `[[0, 0, 0], [α, 0, 1], [1, 1, 0]]` of `A_{3,2}^α`. -/
def dim3A32Matrix (R : Type*) [Zero R] [One R] (α : R) : Matrix (Fin 3) (Fin 3) R :=
  mat3Of 0 0 0 α 0 1 1 1 0
theorem dim3A32Matrix_def (R : Type*) [Zero R] [One R] (α : R) : dim3A32Matrix R α =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then 0
      else if i = 1 then (if j = 0 then α else if j = 1 then 0 else 1)
      else (if j = 0 then 1 else if j = 1 then 1 else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] theorem dim3A32Matrix_apply {R : Type*} [Zero R] [One R] (α : R) (i j : Fin 3) :
    dim3A32Matrix R α i j = if i = 0 then 0
      else if i = 1 then (if j = 0 then α else if j = 1 then 0 else 1)
      else (if j = 0 then 1 else if j = 1 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl
/-- The canonical 3-dimensional evolution algebra `A_{3,2}^α`. -/
abbrev dim3A32Alg (R : Type*) [Zero R] [One R] (α : R) : Type _ := colOfMatrix (dim3A32Matrix R α)

/-- Structure matrix `[[0, α, β], [γ, 0, ε], [1, 1, 1]]` of `A_{3,3}^{α, β, γ, ε}`. -/
def dim3A33Matrix (R : Type*) [Zero R] [One R] (α β γ ε : R) : Matrix (Fin 3) (Fin 3) R :=
  mat3Of 0 α β γ 0 ε 1 1 1
theorem dim3A33Matrix_def (R : Type*) [Zero R] [One R] (α β γ ε : R) : dim3A33Matrix R α β γ ε =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 0 then 0 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then γ else if j = 1 then 0 else ε) else 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] theorem dim3A33Matrix_apply {R : Type*} [Zero R] [One R] (α β γ ε : R)
    (i j : Fin 3) : dim3A33Matrix R α β γ ε i j =
      if i = 0 then (if j = 0 then 0 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then γ else if j = 1 then 0 else ε) else 1 := by
  fin_cases i <;> fin_cases j <;> rfl
/-- The canonical 3-dimensional evolution algebra `A_{3,3}^{α, β, γ, ε}`. -/
abbrev dim3A33Alg (R : Type*) [Zero R] [One R] (α β γ ε : R) : Type _ :=
  colOfMatrix (dim3A33Matrix R α β γ ε)

/-- Structure matrix `[[0, α, β], [1, 0, γ], [0, 1, 1]]` of `A_{3,4}^{α, β, γ}`. -/
def dim3A34Matrix (R : Type*) [Zero R] [One R] (α β γ : R) : Matrix (Fin 3) (Fin 3) R :=
  mat3Of 0 α β 1 0 γ 0 1 1
theorem dim3A34Matrix_def (R : Type*) [Zero R] [One R] (α β γ : R) : dim3A34Matrix R α β γ =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 0 then 0 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then 0 else γ)
      else (if j = 0 then 0 else if j = 1 then 1 else 1) := (rfl)
@[simp, grind =] theorem dim3A34Matrix_apply {R : Type*} [Zero R] [One R] (α β γ : R)
    (i j : Fin 3) : dim3A34Matrix R α β γ i j =
      if i = 0 then (if j = 0 then 0 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then 0 else γ)
      else (if j = 0 then 0 else if j = 1 then 1 else 1) := (rfl)
/-- The canonical 3-dimensional evolution algebra `A_{3,4}^{α, β, γ}`. -/
abbrev dim3A34Alg (R : Type*) [Zero R] [One R] (α β γ : R) : Type _ :=
  colOfMatrix (dim3A34Matrix R α β γ)

/-- Structure matrix `[[0, 1, α], [1, 0, β], [0, 0, 1]]` of `A_{3,5}^{α, β}`. -/
def dim3A35Matrix (R : Type*) [Zero R] [One R] (α β : R) : Matrix (Fin 3) (Fin 3) R :=
  mat3Of 0 1 α 1 0 β 0 0 1
theorem dim3A35Matrix_def (R : Type*) [Zero R] [One R] (α β : R) : dim3A35Matrix R α β =
    Matrix.of fun i j : Fin 3 ↦ if i = 0 then (if j = 0 then 0 else if j = 1 then 1 else α)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then 0 else β)
      else (if j = 0 then 0 else if j = 1 then 0 else 1) := (rfl)
@[simp, grind =] theorem dim3A35Matrix_apply {R : Type*} [Zero R] [One R] (α β : R)
    (i j : Fin 3) : dim3A35Matrix R α β i j =
      if i = 0 then (if j = 0 then 0 else if j = 1 then 1 else α)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then 0 else β)
      else (if j = 0 then 0 else if j = 1 then 0 else 1) := (rfl)
/-- The canonical 3-dimensional evolution algebra `A_{3,5}^{α, β}`. -/
abbrev dim3A35Alg (R : Type*) [Zero R] [One R] (α β : R) : Type _ :=
  colOfMatrix (dim3A35Matrix R α β)

/-- Structure matrix `[[0, α, β], [1, 1, γ], [ε, ζ, 1]]` of `A_{3,6}^{α, β, γ, ε, ζ}`. -/
def dim3A36Matrix (R : Type*) [Zero R] [One R] (α β γ ε ζ : R) : Matrix (Fin 3) (Fin 3) R :=
  mat3Of 0 α β 1 1 γ ε ζ 1
theorem dim3A36Matrix_def (R : Type*) [Zero R] [One R] (α β γ ε ζ : R) :
    dim3A36Matrix R α β γ ε ζ = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 0 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then 1 else γ)
      else (if j = 0 then ε else if j = 1 then ζ else 1) := (rfl)
@[simp, grind =] theorem dim3A36Matrix_apply {R : Type*} [Zero R] [One R] (α β γ ε ζ : R)
    (i j : Fin 3) : dim3A36Matrix R α β γ ε ζ i j =
      if i = 0 then (if j = 0 then 0 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then 1 else if j = 1 then 1 else γ)
      else (if j = 0 then ε else if j = 1 then ζ else 1) := (rfl)
/-- The canonical 3-dimensional evolution algebra `A_{3,6}^{α, β, γ, ε, ζ}`. -/
abbrev dim3A36Alg (R : Type*) [Zero R] [One R] (α β γ ε ζ : R) : Type _ :=
  colOfMatrix (dim3A36Matrix R α β γ ε ζ)

/-- Structure matrix `[[1, α, β], [γ, 1, ε], [ζ, ξ, 1]]` of `A_{3,7}^{α, β, γ, ε, ζ, ξ}`. -/
def dim3A37Matrix (R : Type*) [One R] (α β γ ε ζ ξ : R) : Matrix (Fin 3) (Fin 3) R :=
  mat3Of 1 α β γ 1 ε ζ ξ 1
theorem dim3A37Matrix_def (R : Type*) [One R] (α β γ ε ζ ξ : R) :
    dim3A37Matrix R α β γ ε ζ ξ = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then γ else if j = 1 then 1 else ε)
      else (if j = 0 then ζ else if j = 1 then ξ else 1) := (rfl)
@[simp, grind =] theorem dim3A37Matrix_apply {R : Type*} [One R] (α β γ ε ζ ξ : R)
    (i j : Fin 3) : dim3A37Matrix R α β γ ε ζ ξ i j =
      if i = 0 then (if j = 0 then 1 else if j = 1 then α else β)
      else if i = 1 then (if j = 0 then γ else if j = 1 then 1 else ε)
      else (if j = 0 then ζ else if j = 1 then ξ else 1) := (rfl)
/-- The canonical 3-dimensional evolution algebra `A_{3,7}^{α, β, γ, ε, ζ, ξ}`. -/
abbrev dim3A37Alg (R : Type*) [One R] (α β γ ε ζ ξ : R) : Type _ :=
  colOfMatrix (dim3A37Matrix R α β γ ε ζ ξ)

/-- Sharp validity condition for `A_{3,7}^{α, β, γ, ε, ζ, ξ}`: pairwise linear independence of the
three columns (nonzero `2 × 2` minors). -/
def Dim3A37Valid {R : Type*} [Mul R] [One R] (α β γ ε ζ ξ : R) : Prop :=
  (1 ≠ α * γ ∨ ξ ≠ α * ζ ∨ γ * ξ ≠ ζ) ∧ (ε ≠ β * γ ∨ 1 ≠ β * ζ ∨ γ ≠ ε * ζ) ∧
    (α * ε ≠ β ∨ α ≠ β * ξ ∨ 1 ≠ ε * ξ)
theorem dim3A37Valid_def {R : Type*} [Mul R] [One R] (α β γ ε ζ ξ : R) :
    Dim3A37Valid α β γ ε ζ ξ = ((1 ≠ α * γ ∨ ξ ≠ α * ζ ∨ γ * ξ ≠ ζ) ∧
      (ε ≠ β * γ ∨ 1 ≠ β * ζ ∨ γ ≠ ε * ζ) ∧ (α * ε ≠ β ∨ α ≠ β * ξ ∨ 1 ≠ ε * ξ)) := (rfl)
@[simp, grind =] theorem dim3A37Valid_iff {R : Type*} [Mul R] [One R] {α β γ ε ζ ξ : R} :
    Dim3A37Valid α β γ ε ζ ξ ↔ (1 ≠ α * γ ∨ ξ ≠ α * ζ ∨ γ * ξ ≠ ζ) ∧
      (ε ≠ β * γ ∨ 1 ≠ β * ζ ∨ γ ≠ ε * ζ) ∧ (α * ε ≠ β ∨ α ≠ β * ξ ∨ 1 ≠ ε * ξ) := (Iff.rfl)

theorem isNonDegenerate_dim3A31Alg (F : Type*) [Field F] (α β γ : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim3A31Alg F α β γ) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ by
    fin_cases j <;> [exact ⟨2, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
theorem finrank_dim3A31Alg (F : Type*) [Field F] (α β γ : F) :
    Module.finrank F (dim3A31Alg F α β γ) = 3 :=
  (finrank_colOfMatrix _).trans (Fintype.card_fin 3)
theorem isBlockTraceMatrix_dim3A31 {F : Type*} [Field F] (iRoot α β γ : F) :
    IsBlockTraceMatrix F iRoot [.O 1, .O 1, .O 1]
      ((dim3A31Matrix F α β γ).submatrix blockIdxOOO.symm blockIdxOOO.symm) :=
  (isBlockTraceMatrix_finThree_submatrix_iff iRoot _ _ _ _).mpr
    ⟨by simp, by simp, by simp, Or.inr (Or.inl (by simp)), Or.inr (Or.inr (by simp)),
      Or.inl (by simp)⟩
theorem deltaTrace_dim3A31Alg (F : Type*) [Field F] (α β γ : F) :
    deltaTrace F (dim3A31Alg F α β γ) = [.O 1, .O 1, .O 1] :=
  deltaTrace_finThree_of_isBlockTraceMatrix (.inl rfl) (.inl rfl) (.inl rfl) (by decide) _ _ _
    (isBlockTraceMatrix_dim3A31 0 α β γ)
theorem deltaIndex_dim3A31Alg (F : Type*) [Field F] (α β γ : F) :
    deltaIndex F (dim3A31Alg F α β γ) = [1, 1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3A31Alg]; rfl

theorem isNonDegenerate_dim3A32Alg (F : Type*) [Field F] (α : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim3A32Alg F α) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ by
    fin_cases j <;> [exact ⟨2, by simp⟩; exact ⟨2, by simp⟩; exact ⟨1, by simp⟩]
theorem finrank_dim3A32Alg (F : Type*) [Field F] (α : F) :
    Module.finrank F (dim3A32Alg F α) = 3 := (finrank_colOfMatrix _).trans (Fintype.card_fin 3)
theorem isBlockTraceMatrix_dim3A32_iff {F : Type*} [Field F] (iRoot α : F) :
    IsBlockTraceMatrix F iRoot [.O 1, .O 1, .O 1]
      ((dim3A32Matrix F α).submatrix blockIdxOOO.symm blockIdxOOO.symm) ↔ α ≠ 0 := by
  rw [isBlockTraceMatrix_finThree_submatrix_iff iRoot]; simp
theorem deltaTrace_dim3A32Alg {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    deltaTrace F (dim3A32Alg F α) = [.O 1, .O 1, .O 1] :=
  deltaTrace_finThree_of_isBlockTraceMatrix (.inl rfl) (.inl rfl) (.inl rfl) (by decide) _ _ _
    ((isBlockTraceMatrix_dim3A32_iff 0 α).mpr hα)
theorem deltaIndex_dim3A32Alg {F : Type*} [Field F] {α : F} (hα : α ≠ 0) :
    deltaIndex F (dim3A32Alg F α) = [1, 1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3A32Alg hα]; rfl

theorem isNonDegenerate_dim3A33Alg (F : Type*) [Field F] (α β γ ε : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim3A33Alg F α β γ ε) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun _ ↦ ⟨2, by simp⟩
theorem finrank_dim3A33Alg (F : Type*) [Field F] (α β γ ε : F) :
    Module.finrank F (dim3A33Alg F α β γ ε) = 3 :=
  (finrank_colOfMatrix _).trans (Fintype.card_fin 3)
theorem isBlockTraceMatrix_dim3A33_iff {F : Type*} [Field F] (iRoot α β γ ε : F) :
    IsBlockTraceMatrix F iRoot [.O 1, .O 1, .E 1]
      ((dim3A33Matrix F α β γ ε).submatrix blockIdxOOE.symm blockIdxOOE.symm) ↔
      (α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0) := by
  rw [isBlockTraceMatrix_finThree_submatrix_iff iRoot]
  refine ⟨fun ⟨_, _, _, h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩⟩ <;> by_contra! h <;> simp_all
theorem deltaTrace_dim3A33Alg {F : Type*} [Field F] {α β γ ε : F}
    (h : (α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) :
    deltaTrace F (dim3A33Alg F α β γ ε) = [.O 1, .O 1, .E 1] :=
  deltaTrace_finThree_of_isBlockTraceMatrix (.inl rfl) (.inl rfl) (.inr rfl) (by decide) _ _ _
    ((isBlockTraceMatrix_dim3A33_iff 0 α β γ ε).mpr h)
theorem deltaIndex_dim3A33Alg {F : Type*} [Field F] {α β γ ε : F}
    (h : (α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) :
    deltaIndex F (dim3A33Alg F α β γ ε) = [1, 1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3A33Alg h]; rfl

theorem isNonDegenerate_dim3A34Alg (F : Type*) [Field F] (α β γ : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim3A34Alg F α β γ) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ by
    fin_cases j <;> [exact ⟨1, by simp⟩; exact ⟨2, by simp⟩; exact ⟨2, by simp⟩]
theorem finrank_dim3A34Alg (F : Type*) [Field F] (α β γ : F) :
    Module.finrank F (dim3A34Alg F α β γ) = 3 :=
  (finrank_colOfMatrix _).trans (Fintype.card_fin 3)
theorem isBlockTraceMatrix_dim3A34_iff {F : Type*} [Field F] (iRoot α β γ : F) :
    IsBlockTraceMatrix F iRoot [.O 1, .O 1, .E 1]
      ((dim3A34Matrix F α β γ).submatrix blockIdxOOE.symm blockIdxOOE.symm) ↔ α ≠ β ∨ γ ≠ 0 := by
  rw [isBlockTraceMatrix_finThree_submatrix_iff iRoot]
  refine ⟨fun ⟨_, _, _, _, _, h3⟩ ↦ ?_,
    fun h3 ↦ ⟨by simp, by simp, by simp, Or.inr (Or.inr (by simp)), Or.inr (Or.inr (by simp)),
      ?_⟩⟩ <;> by_contra! h <;> simp_all
theorem deltaTrace_dim3A34Alg {F : Type*} [Field F] {α β γ : F} (h : α ≠ β ∨ γ ≠ 0) :
    deltaTrace F (dim3A34Alg F α β γ) = [.O 1, .O 1, .E 1] :=
  deltaTrace_finThree_of_isBlockTraceMatrix (.inl rfl) (.inl rfl) (.inr rfl) (by decide) _ _ _
    ((isBlockTraceMatrix_dim3A34_iff 0 α β γ).mpr h)
theorem deltaIndex_dim3A34Alg {F : Type*} [Field F] {α β γ : F} (h : α ≠ β ∨ γ ≠ 0) :
    deltaIndex F (dim3A34Alg F α β γ) = [1, 1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3A34Alg h]; rfl

theorem isNonDegenerate_dim3A35Alg (F : Type*) [Field F] (α β : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim3A35Alg F α β) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ by
    fin_cases j <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨2, by simp⟩]
theorem finrank_dim3A35Alg (F : Type*) [Field F] (α β : F) :
    Module.finrank F (dim3A35Alg F α β) = 3 := (finrank_colOfMatrix _).trans (Fintype.card_fin 3)
theorem isBlockTraceMatrix_dim3A35 {F : Type*} [Field F] (iRoot α β : F) :
    IsBlockTraceMatrix F iRoot [.O 1, .O 1, .E 1]
      ((dim3A35Matrix F α β).submatrix blockIdxOOE.symm blockIdxOOE.symm) :=
  (isBlockTraceMatrix_finThree_submatrix_iff iRoot _ _ _ _).mpr
    ⟨by simp, by simp, by simp, Or.inl (by simp), Or.inr (Or.inr (by simp)),
      Or.inr (Or.inl (by simp))⟩
theorem deltaTrace_dim3A35Alg (F : Type*) [Field F] (α β : F) :
    deltaTrace F (dim3A35Alg F α β) = [.O 1, .O 1, .E 1] :=
  deltaTrace_finThree_of_isBlockTraceMatrix (.inl rfl) (.inl rfl) (.inr rfl) (by decide) _ _ _
    (isBlockTraceMatrix_dim3A35 0 α β)
theorem deltaIndex_dim3A35Alg (F : Type*) [Field F] (α β : F) :
    deltaIndex F (dim3A35Alg F α β) = [1, 1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3A35Alg]; rfl

theorem isNonDegenerate_dim3A36Alg (F : Type*) [Field F] (α β γ ε ζ : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim3A36Alg F α β γ ε ζ) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ by
    fin_cases j <;> [exact ⟨1, by simp⟩; exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]
theorem finrank_dim3A36Alg (F : Type*) [Field F] (α β γ ε ζ : F) :
    Module.finrank F (dim3A36Alg F α β γ ε ζ) = 3 :=
  (finrank_colOfMatrix _).trans (Fintype.card_fin 3)
theorem isBlockTraceMatrix_dim3A36_iff {F : Type*} [Field F] (iRoot α β γ ε ζ : F) :
    IsBlockTraceMatrix F iRoot [.O 1, .E 1, .E 1]
      ((dim3A36Matrix F α β γ ε ζ).submatrix blockIdxOEE.symm blockIdxOEE.symm) ↔
      (α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1) := by
  rw [isBlockTraceMatrix_finThree_submatrix_iff iRoot]
  refine ⟨fun ⟨_, _, _, h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩⟩ <;> by_contra! h <;>
    try (simp_all; done)
  · simp only [dim3A36Matrix_apply, Fin.reduceEq, ↓reduceIte, mul_one] at h3
    exact h3.elim (fun ha ↦ ha h.1.symm) fun hb ↦ hb.elim
      (fun hc ↦ hc (by rw [h.1, mul_assoc, h.2, mul_one])) fun hd ↦ hd h.2.symm
  · simp only [dim3A36Matrix_apply, Fin.reduceEq, ↓reduceIte, mul_one] at h
    exact h3.elim (fun ha ↦ ha h.1.symm) fun hb ↦ hb h.2.2.symm
theorem deltaTrace_dim3A36Alg {F : Type*} [Field F] {α β γ ε ζ : F}
    (h : (α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) :
    deltaTrace F (dim3A36Alg F α β γ ε ζ) = [.O 1, .E 1, .E 1] :=
  deltaTrace_finThree_of_isBlockTraceMatrix (.inl rfl) (.inr rfl) (.inr rfl) (by decide) _ _ _
    ((isBlockTraceMatrix_dim3A36_iff 0 α β γ ε ζ).mpr h)
theorem deltaIndex_dim3A36Alg {F : Type*} [Field F] {α β γ ε ζ : F}
    (h : (α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) :
    deltaIndex F (dim3A36Alg F α β γ ε ζ) = [1, 1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3A36Alg h]; rfl

theorem isNonDegenerate_dim3A37Alg (F : Type*) [Field F] (α β γ ε ζ ξ : F) :
    NonAssocAlgebra.IsNonDegenerate F (dim3A37Alg F α β γ ε ζ ξ) :=
  (isNonDegenerate_colOfMatrix_iff _).mpr fun j ↦ ⟨j, by fin_cases j <;> simp⟩
theorem finrank_dim3A37Alg (F : Type*) [Field F] (α β γ ε ζ ξ : F) :
    Module.finrank F (dim3A37Alg F α β γ ε ζ ξ) = 3 :=
  (finrank_colOfMatrix _).trans (Fintype.card_fin 3)
theorem isBlockTraceMatrix_dim3A37_iff {F : Type*} [Field F] (iRoot α β γ ε ζ ξ : F) :
    IsBlockTraceMatrix F iRoot [.E 1, .E 1, .E 1]
      ((dim3A37Matrix F α β γ ε ζ ξ).submatrix blockIdxEEE.symm blockIdxEEE.symm) ↔
      Dim3A37Valid α β γ ε ζ ξ := by
  rw [isBlockTraceMatrix_finThree_submatrix_iff iRoot, dim3A37Valid_iff]; simp
theorem deltaTrace_dim3A37Alg {F : Type*} [Field F] {α β γ ε ζ ξ : F}
    (h : Dim3A37Valid α β γ ε ζ ξ) :
    deltaTrace F (dim3A37Alg F α β γ ε ζ ξ) = [.E 1, .E 1, .E 1] :=
  deltaTrace_finThree_of_isBlockTraceMatrix (.inr rfl) (.inr rfl) (.inr rfl) (by decide) _ _ _
    ((isBlockTraceMatrix_dim3A37_iff 0 α β γ ε ζ ξ).mpr h)
theorem deltaIndex_dim3A37Alg {F : Type*} [Field F] {α β γ ε ζ ξ : F}
    (h : Dim3A37Valid α β γ ε ζ ξ) :
    deltaIndex F (dim3A37Alg F α β γ ε ζ ξ) = [1, 1, 1] := by
  rw [← deltaTrace_map_dim, deltaTrace_dim3A37Alg h]; rfl

/-! ### 3. `G(τ)` orbit reductions in the four `δ = (1, 1, 1)` subcases -/

private theorem exists_pow_eq_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    {n : ℕ} (hn : 0 < n) {c : F} (hc : c ≠ 0) : ∃ x : F, x ≠ 0 ∧ x ^ n = c := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C c : Polynomial F)
    (by rw [Polynomial.degree_X_pow_sub_C hn]; exact ne_of_gt (by exact_mod_cast hn))
  have hpow : x ^ n = c := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hx)
  exact ⟨x, fun h0 ↦ hc (by rw [← hpow, h0, zero_pow hn.ne']), hpow⟩
private theorem isBlockAutMatrix_O1' {F : Type*} [Field F] (iRoot : F) {x : F} (hx : x ≠ 0) :
    IsBlockAutMatrix F iRoot (.O 1) (Matrix.of fun _ _ ↦ x) := by
  refine (isBlockAutMatrix_O_iff iRoot (n := 1)).mpr ⟨x ^ 2, pow_ne_zero 2 hx, ?_⟩
  ext (i : Fin 1) (j : Fin 1); rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change ((Matrix.of fun _ _ ↦ x).transpose * (Matrix.of fun _ _ ↦ x) : Matrix (Fin 1) _ F) 0 0 =
    (x ^ 2 • (1 : Matrix (Fin 1) (Fin 1) F)) 0 0; simp [Matrix.mul_apply, sq]
private theorem isBlockAutMatrix_E1' {F : Type*} [Field F] (iRoot : F) :
    IsBlockAutMatrix F iRoot (.E 1) (Matrix.of fun _ _ ↦ (1 : F)) := by
  refine (isBlockAutMatrix_E_iff iRoot (n := 1)).mpr (isEAlgAutMatrix_iff.mpr
    ⟨fun i _ ↦ ⟨rfl, fun j hj ↦ (hj (Subsingleton.elim j i)).elim,
      fun k hk ↦ (hk (Subsingleton.elim k i)).elim⟩, ?_⟩)
  ext (i : Fin 1) (j : Fin 1); rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change ((Matrix.of fun _ _ ↦ (1 : F)).transpose * (Matrix.of fun _ _ ↦ (1 : F)) :
    Matrix (Fin 1) _ F) 0 0 = (1 : Matrix (Fin 1) (Fin 1) F) 0 0; simp [Matrix.mul_apply]

private noncomputable def diagBlockGL3 {F : Type*} [Field F] {t₀ t₁ t₂ : CanonicalRankOneType}
    (x : Fin 3 → F) (hx : ∀ i, x i ≠ 0) : GL (BlockIdx [t₀, t₁, t₂]) F where
  val := Matrix.diagonal fun p ↦ x ⟨p.1.val, p.1.isLt⟩
  inv := Matrix.diagonal fun p ↦ (x ⟨p.1.val, p.1.isLt⟩)⁻¹
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext p q; rcases eq_or_ne p q with rfl | h <;>
    [simp [mul_inv_cancel₀ (hx _)]; simp [h]]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext p q; rcases eq_or_ne p q with rfl | h <;>
    [simp [inv_mul_cancel₀ (hx _)]; simp [h]]
private noncomputable def permBlockGL3 {F : Type*} [Field F] {t₀ t₁ t₂ : CanonicalRankOneType}
    (σ : Equiv.Perm (Fin ([t₀, t₁, t₂].length)))
    (hσ : ∀ k, ([t₀, t₁, t₂] : List CanonicalRankOneType).get (σ k) = [t₀, t₁, t₂].get k) :
    GL (BlockIdx [t₀, t₁, t₂]) F where
  val := (blockPermEquiv σ hσ).permMatrix F
  inv := ((blockPermEquiv σ hσ)⁻¹).permMatrix F
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
private def vec3 {R : Type*} (x₀ x₁ x₂ : R) : Fin 3 → R :=
  fun i ↦ if i = 0 then x₀ else if i = 1 then x₁ else x₂

section FinThreeBlocks
variable {F : Type*} [Field F] {t₀ t₁ t₂ : CanonicalRankOneType}
  (h₀ : t₀.dim = 1) (h₁ : t₁.dim = 1) (h₂ : t₂.dim = 1)
include h₀ h₁ h₂

private theorem traceAction_permBlockGL3_e (σ : Equiv.Perm (Fin ([t₀, t₁, t₂].length)))
    (hσ : ∀ k, ([t₀, t₁, t₂] : List CanonicalRankOneType).get (σ k) = [t₀, t₁, t₂].get k)
    (M : Matrix (BlockIdx [t₀, t₁, t₂]) (BlockIdx [t₀, t₁, t₂]) F) (i j : Fin 3) :
    traceAction (permBlockGL3 (F := F) σ hσ) M (blockIdxEquivFinThree h₀ h₁ h₂ i)
        (blockIdxEquivFinThree h₀ h₁ h₂ j) =
      M (blockIdxEquivFinThree h₀ h₁ h₂ (σ.symm i))
        (blockIdxEquivFinThree h₀ h₁ h₂ (σ.symm j)) := by
  let π := blockPermEquiv σ hσ
  rw [(traceAction_permMatrix_eq_conj π (p := permBlockGL3 σ hσ) rfl M).2, Matrix.submatrix_apply]
  have hpi (k : Fin 3) : π.symm (blockIdxEquivFinThree h₀ h₁ h₂ k) =
      blockIdxEquivFinThree h₀ h₁ h₂ (σ.symm k) := blockIdx_eq_equiv_finThree h₀ h₁ h₂ _
  rw [hpi i, hpi j]
private theorem traceAction_diagBlockGL3_submatrix {iRoot : F} {x : Fin 3 → F}
    (hx : ∀ i, x i ≠ 0)
    (hA₀ : IsBlockAutMatrix F iRoot t₀ (Matrix.of fun _ _ ↦ x 0))
    (hA₁ : IsBlockAutMatrix F iRoot t₁ (Matrix.of fun _ _ ↦ x 1))
    (hA₂ : IsBlockAutMatrix F iRoot t₂ (Matrix.of fun _ _ ↦ x 2))
    {M : Matrix (BlockIdx [t₀, t₁, t₂]) (BlockIdx [t₀, t₁, t₂]) F} {N : Matrix (Fin 3) (Fin 3) F}
    (hact : ∀ i j : Fin 3,
      (x i)⁻¹ * M (blockIdxEquivFinThree h₀ h₁ h₂ i) (blockIdxEquivFinThree h₀ h₁ h₂ j) *
        (x j) ^ 2 = N i j) :
    ∃ g ∈ traceGroup F iRoot [t₀, t₁, t₂], traceAction g M =
      N.submatrix (blockIdxEquivFinThree h₀ h₁ h₂).symm
        (blockIdxEquivFinThree h₀ h₁ h₂).symm := by
  refine ⟨diagBlockGL3 x hx, blockDiagSubgroup_le_traceGroup F iRoot [t₀, t₁, t₂]
    (mem_blockDiagSubgroup_iff.mpr ⟨fun k ↦ Matrix.of fun _ _ ↦ x ⟨k.val, k.isLt⟩, ?_,
      fun k ↦ by fin_cases k <;> [simpa using hA₀; simpa using hA₁; simpa using hA₂]⟩),
    ext_blockIdx_finThree h₀ h₁ h₂ fun i j ↦ ?_⟩
  · ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; by_cases hk : k₁ = k₂
    · subst hk; have hi : i₁ = i₂ := by
        fin_cases k₁ <;> exact (fin_one_eq_zero' (by assumption) _).trans
          (fin_one_eq_zero' (by assumption) _).symm
      subst hi; simp [diagBlockGL3, Matrix.blockDiagonal'_apply_eq]
    · have hne : (⟨k₁, i₁⟩ : BlockIdx [t₀, t₁, t₂]) ≠ ⟨k₂, i₂⟩ :=
        fun h ↦ hk (congrArg Sigma.fst h)
      simp [diagBlockGL3, Matrix.diagonal_apply_ne _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hk]
  · let g : GL (BlockIdx [t₀, t₁, t₂]) F := diagBlockGL3 x hx
    let D₂ : BlockIdx [t₀, t₁, t₂] → F := fun r ↦ (x ⟨r.1.val, r.1.isLt⟩) ^ 2
    have hhad : hadamardSq (g : Matrix _ _ F) = Matrix.diagonal D₂ := by
      ext r s; rw [hadamardSq_apply]; rcases eq_or_ne r s with rfl | hrs <;>
        [simp [g, diagBlockGL3, D₂]; simp [D₂, g, diagBlockGL3, Matrix.diagonal_apply_ne _ hrs]]
    have hinv : ((g⁻¹ : GL (BlockIdx [t₀, t₁, t₂]) F) : Matrix _ _ F) =
        Matrix.diagonal (fun r : BlockIdx [t₀, t₁, t₂] ↦ (x ⟨r.1.val, r.1.isLt⟩)⁻¹) := rfl
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change traceAction g M _ _ = _; rw [traceAction_eq_gl_inv, hhad, hinv, Matrix.mul_diagonal,
      Matrix.diagonal_mul]; exact hact i j
private theorem algEquiv_submatrix3_of_traceAction {iRoot : F}
    {M : Matrix (BlockIdx [t₀, t₁, t₂]) (BlockIdx [t₀, t₁, t₂]) F} {N : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁, t₂] M) {g : GL (BlockIdx [t₀, t₁, t₂]) F}
    (hg : g ∈ traceGroup F iRoot [t₀, t₁, t₂])
    (hact : traceAction g M = N.submatrix (blockIdxEquivFinThree h₀ h₁ h₂).symm
      (blockIdxEquivFinThree h₀ h₁ h₂).symm) :
    Nonempty (colOfMatrix M ≃ₙₐ[F] colOfMatrix N) :=
  ⟨(colOfMatrixEquivOfTraceAction (isBlockTraceMatrix_iff.mp hM).2.1 hg).symm.trans
    (hact ▸ colOfMatrixSubmatrixEquiv (blockIdxEquivFinThree h₀ h₁ h₂).symm N)⟩
private theorem isBlockTraceMatrix_finThree_col_ne_zero {iRoot : F}
    {M : Matrix (BlockIdx [t₀, t₁, t₂]) (BlockIdx [t₀, t₁, t₂]) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁, t₂] M) (j : Fin 3) :
    ∃ i : Fin 3, M (blockIdxEquivFinThree h₀ h₁ h₂ i) (blockIdxEquivFinThree h₀ h₁ h₂ j) ≠ 0 := by
  let e := blockIdxEquivFinThree h₀ h₁ h₂
  obtain ⟨p, hp⟩ := (isNonDegenerate_colOfMatrix_iff M).mp
    (isBlockTraceMatrix_iff.mp hM).2.2.1 (e j)
  exact ⟨e.symm p, by rw [e.apply_symm_apply]; exact hp⟩
private theorem isBlockTraceMatrix_finThree_minors {iRoot : F}
    {M : Matrix (BlockIdx [t₀, t₁, t₂]) (BlockIdx [t₀, t₁, t₂]) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁, t₂] M) :
    let e := blockIdxEquivFinThree h₀ h₁ h₂
    (M (e 0) (e 0) * M (e 1) (e 1) ≠ M (e 0) (e 1) * M (e 1) (e 0) ∨
      M (e 0) (e 0) * M (e 2) (e 1) ≠ M (e 0) (e 1) * M (e 2) (e 0) ∨
      M (e 1) (e 0) * M (e 2) (e 1) ≠ M (e 1) (e 1) * M (e 2) (e 0)) ∧
    (M (e 0) (e 0) * M (e 1) (e 2) ≠ M (e 0) (e 2) * M (e 1) (e 0) ∨
      M (e 0) (e 0) * M (e 2) (e 2) ≠ M (e 0) (e 2) * M (e 2) (e 0) ∨
      M (e 1) (e 0) * M (e 2) (e 2) ≠ M (e 1) (e 2) * M (e 2) (e 0)) ∧
    (M (e 0) (e 1) * M (e 1) (e 2) ≠ M (e 0) (e 2) * M (e 1) (e 1) ∨
      M (e 0) (e 1) * M (e 2) (e 2) ≠ M (e 0) (e 2) * M (e 2) (e 1) ∨
      M (e 1) (e 1) * M (e 2) (e 2) ≠ M (e 1) (e 2) * M (e 2) (e 1)) := by
  let e := blockIdxEquivFinThree h₀ h₁ h₂
  have hsub : M = (M.submatrix e e).submatrix e.symm e.symm := by ext p q; simp
  rw [hsub] at hM
  exact ((isBlockTraceMatrix_finThree_submatrix_iff iRoot h₀ h₁ h₂ (M.submatrix e e)).mp hM).2.2.2

end FinThreeBlocks

private theorem perm_conj_step {F : Type*} [Field F] {iRoot : F} {t₀ t₁ t₂ : CanonicalRankOneType}
    {M N : Matrix (BlockIdx [t₀, t₁, t₂]) (BlockIdx [t₀, t₁, t₂]) F}
    (hM : IsBlockTraceMatrix F iRoot [t₀, t₁, t₂] M)
    (σ : Equiv.Perm (Fin ([t₀, t₁, t₂].length)))
    (hσ : ∀ k, ([t₀, t₁, t₂] : List CanonicalRankOneType).get (σ k) = [t₀, t₁, t₂].get k)
    (hnext : ∃ g ∈ traceGroup F iRoot [t₀, t₁, t₂],
      traceAction g (traceAction (permBlockGL3 σ hσ) M) = N) :
    ∃ g ∈ traceGroup F iRoot [t₀, t₁, t₂], traceAction g M = N :=
  let hp : permBlockGL3 (F := F) σ hσ ∈ traceGroup F iRoot [t₀, t₁, t₂] :=
    blockPermSubgroup_le_traceGroup F iRoot [t₀, t₁, t₂]
      (mem_blockPermSubgroup_iff.mpr ⟨σ, hσ, rfl⟩)
  let ⟨g, hg, hact⟩ := hnext
  ⟨permBlockGL3 σ hσ * g, mul_mem hp hg, by
    rwa [traceAction_mul (isBlockTraceMatrix_iff.mp hM).2.1 hp g]⟩
private theorem diag_OOO {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.O 1, .O 1, .O 1]) (BlockIdx [.O 1, .O 1, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .O 1] M) :
    M (blockIdxOOO 0) (blockIdxOOO 0) = 0 ∧ M (blockIdxOOO 1) (blockIdxOOO 1) = 0 ∧
      M (blockIdxOOO 2) (blockIdxOOO 2) = 0 :=
  have hd := (isBlockTraceMatrix_iff.mp hM).1
  ⟨(hd 0 _ _).trans (by simp), (hd 1 _ _).trans (by simp), (hd 2 _ _).trans (by simp)⟩
private theorem diag_OOE {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.O 1, .O 1, .E 1]) (BlockIdx [.O 1, .O 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .E 1] M) :
    M (blockIdxOOE 0) (blockIdxOOE 0) = 0 ∧ M (blockIdxOOE 1) (blockIdxOOE 1) = 0 ∧
      M (blockIdxOOE 2) (blockIdxOOE 2) = 1 :=
  have hd := (isBlockTraceMatrix_iff.mp hM).1
  ⟨(hd 0 _ _).trans (by simp), (hd 1 _ _).trans (by simp), (hd 2 _ _).trans (by simp)⟩
private theorem diag_OEE {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.O 1, .E 1, .E 1]) (BlockIdx [.O 1, .E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .E 1, .E 1] M) :
    M (blockIdxOEE 0) (blockIdxOEE 0) = 0 ∧ M (blockIdxOEE 1) (blockIdxOEE 1) = 1 ∧
      M (blockIdxOEE 2) (blockIdxOEE 2) = 1 :=
  have hd := (isBlockTraceMatrix_iff.mp hM).1
  ⟨(hd 0 _ _).trans (by simp), (hd 1 _ _).trans (by simp), (hd 2 _ _).trans (by simp)⟩
private theorem diag_step_OOO {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.O 1, .O 1, .O 1]) (BlockIdx [.O 1, .O 1, .O 1]) F}
    {N : Matrix (Fin 3) (Fin 3) F} {x₀ x₁ x₂ : F} (h0 : x₀ ≠ 0) (h1 : x₁ ≠ 0) (h2 : x₂ ≠ 0)
    (hact : ∀ i j : Fin 3,
      (vec3 x₀ x₁ x₂ i)⁻¹ * M (blockIdxOOO i) (blockIdxOOO j) * (vec3 x₀ x₁ x₂ j) ^ 2 = N i j) :
    ∃ g ∈ traceGroup F iRoot [.O 1, .O 1, .O 1],
      traceAction g M = N.submatrix blockIdxOOO.symm blockIdxOOO.symm :=
  traceAction_diagBlockGL3_submatrix dO dO dO (fun i ↦ by fin_cases i <;> simp [vec3, h0, h1, h2])
    (isBlockAutMatrix_O1' iRoot h0) (isBlockAutMatrix_O1' iRoot h1)
    (isBlockAutMatrix_O1' iRoot h2) hact
private theorem diag_step_OOE {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.O 1, .O 1, .E 1]) (BlockIdx [.O 1, .O 1, .E 1]) F}
    {N : Matrix (Fin 3) (Fin 3) F} {x₀ x₁ : F} (h0 : x₀ ≠ 0) (h1 : x₁ ≠ 0)
    (hact : ∀ i j : Fin 3,
      (vec3 x₀ x₁ 1 i)⁻¹ * M (blockIdxOOE i) (blockIdxOOE j) * (vec3 x₀ x₁ 1 j) ^ 2 = N i j) :
    ∃ g ∈ traceGroup F iRoot [.O 1, .O 1, .E 1],
      traceAction g M = N.submatrix blockIdxOOE.symm blockIdxOOE.symm :=
  traceAction_diagBlockGL3_submatrix dO dO dE (fun i ↦ by fin_cases i <;> simp [vec3, h0, h1])
    (isBlockAutMatrix_O1' iRoot h0) (isBlockAutMatrix_O1' iRoot h1) (isBlockAutMatrix_E1' iRoot)
    hact

private theorem exists_traceGroup_dim3A31_of_cycle {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1, .O 1]) (BlockIdx [.O 1, .O 1, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .O 1] M)
    (h01 : M (blockIdxOOO 0) (blockIdxOOO 1) ≠ 0) (h12 : M (blockIdxOOO 1) (blockIdxOOO 2) ≠ 0)
    (h20 : M (blockIdxOOO 2) (blockIdxOOO 0) ≠ 0) :
    ∃ (α β γ : F) (g : GL (BlockIdx [.O 1, .O 1, .O 1]) F),
      g ∈ traceGroup F iRoot [.O 1, .O 1, .O 1] ∧
      traceAction g M = (dim3A31Matrix F α β γ).submatrix blockIdxOOO.symm blockIdxOOO.symm := by
  obtain ⟨hd0, hd1, hd2⟩ := diag_OOO hM
  have hprod : M (blockIdxOOO 2) (blockIdxOOO 0) * M (blockIdxOOO 0) (blockIdxOOO 1) ^ 2 *
      M (blockIdxOOO 1) (blockIdxOOO 2) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h20 (pow_ne_zero 2 h01)) (pow_ne_zero 4 h12)
  obtain ⟨x₂, hx₂, hx₂_pow⟩ :=
    exists_pow_eq_of_isAlgClosed (by decide : 0 < 7) (inv_ne_zero hprod)
  let x₁ : F := M (blockIdxOOO 1) (blockIdxOOO 2) * x₂ ^ 2
  let x₀ : F := M (blockIdxOOO 0) (blockIdxOOO 1) * x₁ ^ 2
  have hx₁ : x₁ ≠ 0 := mul_ne_zero h12 (pow_ne_zero 2 hx₂)
  have hx₀ : x₀ ≠ 0 := mul_ne_zero h01 (pow_ne_zero 2 hx₁)
  let α := x₀⁻¹ * M (blockIdxOOO 0) (blockIdxOOO 2) * x₂ ^ 2
  let β := x₁⁻¹ * M (blockIdxOOO 1) (blockIdxOOO 0) * x₀ ^ 2
  let γ := x₂⁻¹ * M (blockIdxOOO 2) (blockIdxOOO 1) * x₁ ^ 2
  obtain ⟨g, hg, hact⟩ := diag_step_OOO (M := M) (N := dim3A31Matrix F α β γ) hx₀ hx₁ hx₂
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [vec3, dim3A31Matrix_apply] <;>
        (try (simp [hd0, hd1, hd2]; done)) <;> try rfl
      · change x₀⁻¹ * M (blockIdxOOO 0) (blockIdxOOO 1) * x₁ ^ 2 = 1
        dsimp only [x₀]; field_simp [h01, hx₁]
      · change x₁⁻¹ * M (blockIdxOOO 1) (blockIdxOOO 2) * x₂ ^ 2 = 1
        dsimp only [x₁]; field_simp [h12, hx₂]
      · change x₂⁻¹ * M (blockIdxOOO 2) (blockIdxOOO 0) * x₀ ^ 2 = 1
        rw [show x₂⁻¹ * M (blockIdxOOO 2) (blockIdxOOO 0) * x₀ ^ 2 =
            (M (blockIdxOOO 2) (blockIdxOOO 0) * M (blockIdxOOO 0) (blockIdxOOO 1) ^ 2 *
              M (blockIdxOOO 1) (blockIdxOOO 2) ^ 4) * x₂ ^ 7 by
          dsimp only [x₀, x₁]; field_simp [hx₂], hx₂_pow, mul_inv_cancel₀ hprod]
  exact ⟨α, β, γ, g, hg, hact⟩

private theorem exists_traceGroup_dim3A32_of_zero_row0 {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1, .O 1]) (BlockIdx [.O 1, .O 1, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .O 1] M)
    (hr0 : ∀ j : Fin 3, M (blockIdxOOO 0) (blockIdxOOO j) = 0) :
    ∃ (α : F) (g : GL (BlockIdx [.O 1, .O 1, .O 1]) F), α ≠ 0 ∧
      g ∈ traceGroup F iRoot [.O 1, .O 1, .O 1] ∧
      traceAction g M = (dim3A32Matrix F α).submatrix blockIdxOOO.symm blockIdxOOO.symm := by
  obtain ⟨_, hd1, hd2⟩ := diag_OOO hM
  have h00 := hr0 0; have h01 := hr0 1; have h02 := hr0 2
  have h21 : M (blockIdxOOO 2) (blockIdxOOO 1) ≠ 0 := by
    obtain ⟨i, hi⟩ := isBlockTraceMatrix_finThree_col_ne_zero dO dO dO hM 1
    fin_cases i <;> [exact (hi h01).elim; exact (hi hd1).elim; exact hi]
  have h12 : M (blockIdxOOO 1) (blockIdxOOO 2) ≠ 0 := by
    obtain ⟨i, hi⟩ := isBlockTraceMatrix_finThree_col_ne_zero dO dO dO hM 2
    fin_cases i <;> [exact (hi h02).elim; exact hi; exact (hi hd2).elim]
  obtain ⟨hm01, hm02, _⟩ := isBlockTraceMatrix_finThree_minors dO dO dO hM
  have h10 : M (blockIdxOOO 1) (blockIdxOOO 0) ≠ 0 := fun h0 ↦ by
    rcases hm01 with h | h | h <;> exact h (by simp [h00, h01, hd1, h0])
  have h20 : M (blockIdxOOO 2) (blockIdxOOO 0) ≠ 0 := fun h0 ↦ by
    rcases hm02 with h | h | h <;> exact h (by simp [h00, h02, hd2, h0])
  have hprod : M (blockIdxOOO 2) (blockIdxOOO 1) * M (blockIdxOOO 1) (blockIdxOOO 2) ^ 2 ≠ 0 :=
    mul_ne_zero h21 (pow_ne_zero 2 h12)
  obtain ⟨x₂, hx₂, hx₂_cube⟩ :=
    exists_pow_eq_of_isAlgClosed (by decide : 0 < 3) (inv_ne_zero hprod)
  let x₁ : F := M (blockIdxOOO 1) (blockIdxOOO 2) * x₂ ^ 2
  have hx₁ : x₁ ≠ 0 := mul_ne_zero h12 (pow_ne_zero 2 hx₂)
  obtain ⟨x₀, hx₀, hx₀_sq⟩ := exists_pow_eq_of_isAlgClosed (by decide : 0 < 2)
    (mul_ne_zero hx₂ (inv_ne_zero h20))
  let α := x₁⁻¹ * M (blockIdxOOO 1) (blockIdxOOO 0) * x₀ ^ 2
  have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hx₁) h10) (pow_ne_zero 2 hx₀)
  obtain ⟨g, hg, hact⟩ := diag_step_OOO (M := M) (N := dim3A32Matrix F α) hx₀ hx₁ hx₂ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [vec3, dim3A32Matrix_apply] <;>
      (try (simp [h00, h01, h02, hd1, hd2]; done)) <;> try rfl
    · change x₁⁻¹ * M (blockIdxOOO 1) (blockIdxOOO 2) * x₂ ^ 2 = 1
      dsimp only [x₁]; field_simp [h12, hx₂]
    · change x₂⁻¹ * M (blockIdxOOO 2) (blockIdxOOO 0) * x₀ ^ 2 = 1
      rw [hx₀_sq]; field_simp [hx₂, h20]
    · change x₂⁻¹ * M (blockIdxOOO 2) (blockIdxOOO 1) * x₁ ^ 2 = 1
      rw [show x₂⁻¹ * M (blockIdxOOO 2) (blockIdxOOO 1) * x₁ ^ 2 =
          (M (blockIdxOOO 2) (blockIdxOOO 1) * M (blockIdxOOO 1) (blockIdxOOO 2) ^ 2) * x₂ ^ 3
        by dsimp only [x₁]; field_simp [hx₂], hx₂_cube, mul_inv_cancel₀ hprod]
  exact ⟨α, g, hα, hg, hact⟩

/-- Subcase `(O₁, O₁, O₁)`: every block-canonical matrix in `E(O₁, O₁, O₁)` lies in the
`G(O₁, O₁, O₁)`-orbit of either `A_{3,1}^{α, β, γ}` or `A_{3,2}^α` (`α ≠ 0`). -/
theorem exists_traceGroup_dim3_OOO_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1, .O 1]) (BlockIdx [.O 1, .O 1, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .O 1] M) :
    (∃ (α β γ : F) (g : GL (BlockIdx [.O 1, .O 1, .O 1]) F),
      g ∈ traceGroup F iRoot [.O 1, .O 1, .O 1] ∧
      traceAction g M = (dim3A31Matrix F α β γ).submatrix blockIdxOOO.symm blockIdxOOO.symm) ∨
    (∃ (α : F) (g : GL (BlockIdx [.O 1, .O 1, .O 1]) F), α ≠ 0 ∧
      g ∈ traceGroup F iRoot [.O 1, .O 1, .O 1] ∧
      traceAction g M = (dim3A32Matrix F α).submatrix blockIdxOOO.symm blockIdxOOO.symm) := by
  obtain ⟨hd0, hd1, hd2⟩ := diag_OOO hM
  have hσ_all (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
      ([.O 1, .O 1, .O 1] : List CanonicalRankOneType).get (σ k) = [.O 1, .O 1, .O 1].get k := by
    generalize σ k = m; fin_cases k <;> fin_cases m <;> rfl
  have hpm (σ : Equiv.Perm (Fin 3)) :
      permBlockGL3 (F := F) σ (hσ_all σ) ∈ traceGroup F iRoot [.O 1, .O 1, .O 1] :=
    blockPermSubgroup_le_traceGroup F iRoot _ (mem_blockPermSubgroup_iff.mpr ⟨σ, hσ_all σ, rfl⟩)
  by_cases hc1 : M (blockIdxOOO 0) (blockIdxOOO 1) ≠ 0 ∧ M (blockIdxOOO 1) (blockIdxOOO 2) ≠ 0 ∧
      M (blockIdxOOO 2) (blockIdxOOO 0) ≠ 0
  · exact Or.inl (exists_traceGroup_dim3A31_of_cycle hM hc1.1 hc1.2.1 hc1.2.2)
  · by_cases hc2 : M (blockIdxOOO 1) (blockIdxOOO 0) ≠ 0 ∧ M (blockIdxOOO 2) (blockIdxOOO 1) ≠ 0 ∧
        M (blockIdxOOO 0) (blockIdxOOO 2) ≠ 0
    · left; let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      obtain ⟨α, β, γ, g, hg, hact⟩ := exists_traceGroup_dim3A31_of_cycle
        (traceAction_mem_isBlockTraceMatrix hM (hpm σ))
        (by rw [traceAction_permBlockGL3_e]; exact hc2.1)
        (by rw [traceAction_permBlockGL3_e]; exact hc2.2.2)
        (by rw [traceAction_permBlockGL3_e]; exact hc2.2.1)
      obtain ⟨g', hg', hact'⟩ := perm_conj_step hM σ (hσ_all σ) ⟨g, hg, hact⟩
      exact ⟨α, β, γ, g', hg', hact'⟩
    · right; obtain ⟨hm01, hm02, hm12⟩ := isBlockTraceMatrix_finThree_minors dO dO dO hM
      have hp01 : M (blockIdxOOO 0) (blockIdxOOO 1) ≠ 0 ∨ M (blockIdxOOO 1) (blockIdxOOO 0) ≠ 0 :=
        by by_contra! h; rcases hm01 with hm | hm | hm <;> exact hm (by simp [hd0, hd1, h.1, h.2])
      have hp02 : M (blockIdxOOO 0) (blockIdxOOO 2) ≠ 0 ∨ M (blockIdxOOO 2) (blockIdxOOO 0) ≠ 0 :=
        by by_contra! h; rcases hm02 with hm | hm | hm <;> exact hm (by simp [hd0, hd2, h.1, h.2])
      have hp12 : M (blockIdxOOO 1) (blockIdxOOO 2) ≠ 0 ∨ M (blockIdxOOO 2) (blockIdxOOO 1) ≠ 0 :=
        by by_contra! h; rcases hm12 with hm | hm | hm <;> exact hm (by simp [hd1, hd2, h.1, h.2])
      have hcol (j : Fin 3) := isBlockTraceMatrix_finThree_col_ne_zero dO dO dO hM j
      have hrow_zero : (∀ j : Fin 3, M (blockIdxOOO 0) (blockIdxOOO j) = 0) ∨
          (∀ j : Fin 3, M (blockIdxOOO 1) (blockIdxOOO j) = 0) ∨
          (∀ j : Fin 3, M (blockIdxOOO 2) (blockIdxOOO j) = 0) := by
        by_cases ha : M (blockIdxOOO 0) (blockIdxOOO 1) = 0
        · by_cases hf : M (blockIdxOOO 0) (blockIdxOOO 2) = 0
          · exact Or.inl fun j ↦ by fin_cases j <;> assumption
          · obtain ⟨i, hi⟩ := hcol 1
            have h21 : M (blockIdxOOO 2) (blockIdxOOO 1) ≠ 0 := by
              fin_cases i <;> [exact (hi ha).elim; exact (hi hd1).elim; exact hi]
            exact (hc2 ⟨hp01.resolve_left (not_not.mpr ha), h21, hf⟩).elim
        · by_cases hb : M (blockIdxOOO 1) (blockIdxOOO 2) = 0
          · by_cases hd : M (blockIdxOOO 1) (blockIdxOOO 0) = 0
            · exact Or.inr (Or.inl fun j ↦ by fin_cases j <;> assumption)
            · obtain ⟨i, hi⟩ := hcol 2
              have h02 : M (blockIdxOOO 0) (blockIdxOOO 2) ≠ 0 := by
                fin_cases i <;> [exact hi; exact (hi hb).elim; exact (hi hd2).elim]
              exact (hc2 ⟨hd, hp12.resolve_left (not_not.mpr hb), h02⟩).elim
          · have hc : M (blockIdxOOO 2) (blockIdxOOO 0) = 0 := by
              by_contra h20; exact hc1 ⟨ha, hb, h20⟩
            by_cases he : M (blockIdxOOO 2) (blockIdxOOO 1) = 0
            · exact Or.inr (Or.inr fun j ↦ by fin_cases j <;> assumption)
            · obtain ⟨i, hi⟩ := hcol 0
              have h10 : M (blockIdxOOO 1) (blockIdxOOO 0) ≠ 0 := by
                fin_cases i <;> [exact (hi hd0).elim; exact hi; exact (hi hc).elim]
              exact (hc2 ⟨h10, he, hp02.resolve_right (not_not.mpr hc)⟩).elim
      rcases hrow_zero with hr0 | hr1 | hr2
      · exact exists_traceGroup_dim3A32_of_zero_row0 hM hr0
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        obtain ⟨α, g, hα, hg, hact⟩ := exists_traceGroup_dim3A32_of_zero_row0
          (traceAction_mem_isBlockTraceMatrix hM (hpm σ))
          fun j ↦ by rw [traceAction_permBlockGL3_e]; exact hr1 (σ.symm j)
        obtain ⟨g', hg', hact'⟩ := perm_conj_step hM σ (hσ_all σ) ⟨g, hg, hact⟩
        exact ⟨α, g', hα, hg', hact'⟩
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        obtain ⟨α, g, hα, hg, hact⟩ := exists_traceGroup_dim3A32_of_zero_row0
          (traceAction_mem_isBlockTraceMatrix hM (hpm σ))
          fun j ↦ by rw [traceAction_permBlockGL3_e]; exact hr2 (σ.symm j)
        obtain ⟨g', hg', hact'⟩ := perm_conj_step hM σ (hσ_all σ) ⟨g, hg, hact⟩
        exact ⟨α, g', hα, hg', hact'⟩

/-- Subcase `(O₁, O₁, O₁)`: every block-canonical matrix in `E(O₁, O₁, O₁)` gives an algebra
isomorphic to `A_{3,1}^{α, β, γ}` or `A_{3,2}^α` (`α ≠ 0`). -/
theorem nonempty_algEquiv_dim3_OOO_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1, .O 1]) (BlockIdx [.O 1, .O 1, .O 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .O 1] M) :
    (∃ α β γ : F, Nonempty (colOfMatrix M ≃ₙₐ[F] dim3A31Alg F α β γ)) ∨
      (∃ α : F, α ≠ 0 ∧ Nonempty (colOfMatrix M ≃ₙₐ[F] dim3A32Alg F α)) := by
  rcases exists_traceGroup_dim3_OOO_of_isBlockTraceMatrix hM with
    ⟨α, β, γ, _, hg, hact⟩ | ⟨α, _, hα, hg, hact⟩
  · exact Or.inl ⟨α, β, γ, algEquiv_submatrix3_of_traceAction dO dO dO hM hg hact⟩
  · exact Or.inr ⟨α, hα, algEquiv_submatrix3_of_traceAction dO dO dO hM hg hact⟩

private theorem exists_traceGroup_dim3A34_of_z20 {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1, .E 1]) (BlockIdx [.O 1, .O 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .E 1] M)
    (h20 : M (blockIdxOOE 2) (blockIdxOOE 0) = 0)
    (h21 : M (blockIdxOOE 2) (blockIdxOOE 1) ≠ 0) :
    ∃ (α β γ : F) (g : GL (BlockIdx [.O 1, .O 1, .E 1]) F), (α ≠ β ∨ γ ≠ 0) ∧
      g ∈ traceGroup F iRoot [.O 1, .O 1, .E 1] ∧
      traceAction g M = (dim3A34Matrix F α β γ).submatrix blockIdxOOE.symm blockIdxOOE.symm := by
  obtain ⟨hd0, hd1, hd2⟩ := diag_OOE hM
  have h10 : M (blockIdxOOE 1) (blockIdxOOE 0) ≠ 0 := by
    obtain ⟨i, hi⟩ := isBlockTraceMatrix_finThree_col_ne_zero dO dO dE hM 0
    fin_cases i <;> [exact (hi hd0).elim; exact hi; exact (hi h20).elim]
  obtain ⟨x₁, hx₁, hx₁_sq⟩ := exists_pow_eq_of_isAlgClosed (by decide : 0 < 2) (inv_ne_zero h21)
  obtain ⟨x₀, hx₀, hx₀_sq⟩ := exists_pow_eq_of_isAlgClosed (by decide : 0 < 2)
    (mul_ne_zero hx₁ (inv_ne_zero h10))
  let α := x₀⁻¹ * M (blockIdxOOE 0) (blockIdxOOE 1) * x₁ ^ 2
  let β := x₀⁻¹ * M (blockIdxOOE 0) (blockIdxOOE 2)
  let γ := x₁⁻¹ * M (blockIdxOOE 1) (blockIdxOOE 2)
  obtain ⟨g, hg, hact⟩ := diag_step_OOE (M := M) (N := dim3A34Matrix F α β γ) hx₀ hx₁ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [vec3, dim3A34Matrix_apply] <;>
      (try (simp [hd0, hd1, hd2, h20, β, γ]; done)) <;> try rfl
    · change x₁⁻¹ * M (blockIdxOOE 1) (blockIdxOOE 0) * x₀ ^ 2 = 1
      rw [hx₀_sq]; field_simp [hx₁, h10]
    · change (1 : F)⁻¹ * M (blockIdxOOE 2) (blockIdxOOE 1) * x₁ ^ 2 = 1
      rw [hx₁_sq]; field_simp [h21]
  exact ⟨α, β, γ, g, (isBlockTraceMatrix_dim3A34_iff iRoot α β γ).mp
    (hact ▸ traceAction_mem_isBlockTraceMatrix hM hg), hg, hact⟩

/-- Subcase `(O₁, O₁, E₁)`: every block-canonical matrix in `E(O₁, O₁, E₁)` lies in the
`G(O₁, O₁, E₁)`-orbit of `A_{3,3}^{α, β, γ, ε}`, `A_{3,4}^{α, β, γ}`, or `A_{3,5}^{α, β}` under
their exact validity conditions. -/
theorem exists_traceGroup_dim3_OOE_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1, .E 1]) (BlockIdx [.O 1, .O 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .E 1] M) :
    (∃ (α β γ ε : F) (g : GL (BlockIdx [.O 1, .O 1, .E 1]) F),
      ((α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) ∧
      g ∈ traceGroup F iRoot [.O 1, .O 1, .E 1] ∧
      traceAction g M = (dim3A33Matrix F α β γ ε).submatrix blockIdxOOE.symm blockIdxOOE.symm) ∨
    (∃ (α β γ : F) (g : GL (BlockIdx [.O 1, .O 1, .E 1]) F),
      (α ≠ β ∨ γ ≠ 0) ∧ g ∈ traceGroup F iRoot [.O 1, .O 1, .E 1] ∧
      traceAction g M = (dim3A34Matrix F α β γ).submatrix blockIdxOOE.symm blockIdxOOE.symm) ∨
    (∃ (α β : F) (g : GL (BlockIdx [.O 1, .O 1, .E 1]) F),
      g ∈ traceGroup F iRoot [.O 1, .O 1, .E 1] ∧
      traceAction g M = (dim3A35Matrix F α β).submatrix blockIdxOOE.symm blockIdxOOE.symm) := by
  obtain ⟨hd0, hd1, hd2⟩ := diag_OOE hM
  by_cases h20 : M (blockIdxOOE 2) (blockIdxOOE 0) = 0
  · by_cases h21 : M (blockIdxOOE 2) (blockIdxOOE 1) = 0
    · right; right
      have h10 : M (blockIdxOOE 1) (blockIdxOOE 0) ≠ 0 := by
        obtain ⟨i, hi⟩ := isBlockTraceMatrix_finThree_col_ne_zero dO dO dE hM 0
        fin_cases i <;> [exact (hi hd0).elim; exact hi; exact (hi h20).elim]
      have h01 : M (blockIdxOOE 0) (blockIdxOOE 1) ≠ 0 := by
        obtain ⟨i, hi⟩ := isBlockTraceMatrix_finThree_col_ne_zero dO dO dE hM 1
        fin_cases i <;> [exact hi; exact (hi hd1).elim; exact (hi h21).elim]
      have hprod :
          M (blockIdxOOE 0) (blockIdxOOE 1) * M (blockIdxOOE 1) (blockIdxOOE 0) ^ 2 ≠ 0 :=
        mul_ne_zero h01 (pow_ne_zero 2 h10)
      obtain ⟨x₀, hx₀, hx₀_cube⟩ := exists_pow_eq_of_isAlgClosed (by decide : 0 < 3)
        (inv_ne_zero hprod)
      let x₁ : F := M (blockIdxOOE 1) (blockIdxOOE 0) * x₀ ^ 2
      have hx₁ : x₁ ≠ 0 := mul_ne_zero h10 (pow_ne_zero 2 hx₀)
      let α := x₀⁻¹ * M (blockIdxOOE 0) (blockIdxOOE 2)
      let β := x₁⁻¹ * M (blockIdxOOE 1) (blockIdxOOE 2)
      obtain ⟨g, hg, hact⟩ := diag_step_OOE (M := M) (N := dim3A35Matrix F α β) hx₀ hx₁
        fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp only [vec3, dim3A35Matrix_apply] <;>
            try (simp [hd0, hd1, hd2, h20, h21, α, β]; done)
          · change x₀⁻¹ * M (blockIdxOOE 0) (blockIdxOOE 1) * x₁ ^ 2 = 1
            rw [show x₀⁻¹ * M (blockIdxOOE 0) (blockIdxOOE 1) * x₁ ^ 2 =
                (M (blockIdxOOE 0) (blockIdxOOE 1) * M (blockIdxOOE 1) (blockIdxOOE 0) ^ 2) *
                  x₀ ^ 3 by dsimp only [x₁]; field_simp [hx₀], hx₀_cube, mul_inv_cancel₀ hprod]
          · change x₁⁻¹ * M (blockIdxOOE 1) (blockIdxOOE 0) * x₀ ^ 2 = 1
            dsimp only [x₁]; field_simp [h10, hx₀]
      exact ⟨α, β, g, hg, hact⟩
    · exact Or.inr (Or.inl (exists_traceGroup_dim3A34_of_z20 hM h20 h21))
  · by_cases h21 : M (blockIdxOOE 2) (blockIdxOOE 1) = 0
    · right; left; let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hσ : ∀ k, ([.O 1, .O 1, .E 1] : List CanonicalRankOneType).get (σ k) =
          [.O 1, .O 1, .E 1].get k := fun k ↦ by fin_cases k <;> rfl
      have hp : permBlockGL3 (F := F) σ hσ ∈ traceGroup F iRoot [.O 1, .O 1, .E 1] :=
        blockPermSubgroup_le_traceGroup F iRoot _ (mem_blockPermSubgroup_iff.mpr ⟨σ, hσ, rfl⟩)
      obtain ⟨α, β, γ, g, hval, hg, hact⟩ := exists_traceGroup_dim3A34_of_z20
        (traceAction_mem_isBlockTraceMatrix hM hp)
        (by rw [traceAction_permBlockGL3_e]; exact h21)
        (by rw [traceAction_permBlockGL3_e]; exact h20)
      obtain ⟨g', hg', hact'⟩ := perm_conj_step hM σ hσ ⟨g, hg, hact⟩
      exact ⟨α, β, γ, g', hval, hg', hact'⟩
    · left
      obtain ⟨x₀, hx₀, hx₀_sq⟩ :=
        exists_pow_eq_of_isAlgClosed (by decide : 0 < 2) (inv_ne_zero h20)
      obtain ⟨x₁, hx₁, hx₁_sq⟩ :=
        exists_pow_eq_of_isAlgClosed (by decide : 0 < 2) (inv_ne_zero h21)
      let α := x₀⁻¹ * M (blockIdxOOE 0) (blockIdxOOE 1) * x₁ ^ 2
      let β := x₀⁻¹ * M (blockIdxOOE 0) (blockIdxOOE 2)
      let γ := x₁⁻¹ * M (blockIdxOOE 1) (blockIdxOOE 0) * x₀ ^ 2
      let ε := x₁⁻¹ * M (blockIdxOOE 1) (blockIdxOOE 2)
      obtain ⟨g, hg, hact⟩ := diag_step_OOE (M := M) (N := dim3A33Matrix F α β γ ε) hx₀ hx₁
        fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp only [vec3, dim3A33Matrix_apply] <;>
            (try (simp [hd0, hd1, hd2, β, ε]; done)) <;> try rfl
          · change (1 : F)⁻¹ * M (blockIdxOOE 2) (blockIdxOOE 0) * x₀ ^ 2 = 1
            rw [hx₀_sq]; field_simp [h20]
          · change (1 : F)⁻¹ * M (blockIdxOOE 2) (blockIdxOOE 1) * x₁ ^ 2 = 1
            rw [hx₁_sq]; field_simp [h21]
      exact ⟨α, β, γ, ε, g, (isBlockTraceMatrix_dim3A33_iff iRoot α β γ ε).mp
        (hact ▸ traceAction_mem_isBlockTraceMatrix hM hg), hg, hact⟩

/-- Subcase `(O₁, O₁, E₁)`: every block-canonical matrix in `E(O₁, O₁, E₁)` gives an algebra
isomorphic to `A_{3,3}`, `A_{3,4}`, or `A_{3,5}` under their exact validity conditions. -/
theorem nonempty_algEquiv_dim3_OOE_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .O 1, .E 1]) (BlockIdx [.O 1, .O 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .O 1, .E 1] M) :
    (∃ α β γ ε : F, ((α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) ∧
        Nonempty (colOfMatrix M ≃ₙₐ[F] dim3A33Alg F α β γ ε)) ∨
      (∃ α β γ : F, (α ≠ β ∨ γ ≠ 0) ∧ Nonempty (colOfMatrix M ≃ₙₐ[F] dim3A34Alg F α β γ)) ∨
      (∃ α β : F, Nonempty (colOfMatrix M ≃ₙₐ[F] dim3A35Alg F α β)) := by
  rcases exists_traceGroup_dim3_OOE_of_isBlockTraceMatrix hM with
    ⟨α, β, γ, ε, _, hval, hg, hact⟩ | ⟨α, β, γ, _, hval, hg, hact⟩ | ⟨α, β, _, hg, hact⟩
  · exact Or.inl ⟨α, β, γ, ε, hval, algEquiv_submatrix3_of_traceAction dO dO dE hM hg hact⟩
  · exact Or.inr (Or.inl ⟨α, β, γ, hval, algEquiv_submatrix3_of_traceAction dO dO dE hM hg hact⟩)
  · exact Or.inr (Or.inr ⟨α, β, algEquiv_submatrix3_of_traceAction dO dO dE hM hg hact⟩)

private theorem exists_traceGroup_dim3A36_of_nz10 {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .E 1, .E 1]) (BlockIdx [.O 1, .E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .E 1, .E 1] M)
    (h10 : M (blockIdxOEE 1) (blockIdxOEE 0) ≠ 0) :
    ∃ (α β γ ε ζ : F) (g : GL (BlockIdx [.O 1, .E 1, .E 1]) F),
      ((α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) ∧
      g ∈ traceGroup F iRoot [.O 1, .E 1, .E 1] ∧
      traceAction g M =
        (dim3A36Matrix F α β γ ε ζ).submatrix blockIdxOEE.symm blockIdxOEE.symm := by
  obtain ⟨hd0, hd1, hd2⟩ := diag_OEE hM
  obtain ⟨x₀, hx₀, hx₀_sq⟩ := exists_pow_eq_of_isAlgClosed (by decide : 0 < 2) (inv_ne_zero h10)
  let α := x₀⁻¹ * M (blockIdxOEE 0) (blockIdxOEE 1)
  let β := x₀⁻¹ * M (blockIdxOEE 0) (blockIdxOEE 2)
  let γ := M (blockIdxOEE 1) (blockIdxOEE 2)
  let ε := M (blockIdxOEE 2) (blockIdxOEE 0) * x₀ ^ 2
  let ζ := M (blockIdxOEE 2) (blockIdxOEE 1)
  obtain ⟨g, hg, hact⟩ := traceAction_diagBlockGL3_submatrix (x := vec3 x₀ 1 1) (M := M)
    (N := dim3A36Matrix F α β γ ε ζ) dO dE dE (fun i ↦ by fin_cases i <;> simp [vec3, hx₀])
    (isBlockAutMatrix_O1' iRoot hx₀) (isBlockAutMatrix_E1' iRoot) (isBlockAutMatrix_E1' iRoot)
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [vec3, dim3A36Matrix_apply] <;>
        try (simp [hd0, hd1, hd2, α, β, γ, ε, ζ]; done)
      change (1 : F)⁻¹ * M (blockIdxOEE 1) (blockIdxOEE 0) * x₀ ^ 2 = 1
      rw [hx₀_sq]; field_simp [h10]
  exact ⟨α, β, γ, ε, ζ, g, (isBlockTraceMatrix_dim3A36_iff iRoot α β γ ε ζ).mp
    (hact ▸ traceAction_mem_isBlockTraceMatrix hM hg), hg, hact⟩

/-- Subcase `(O₁, E₁, E₁)`: every block-canonical matrix in `E(O₁, E₁, E₁)` lies in the
`G(O₁, E₁, E₁)`-orbit of `A_{3,6}^{α, β, γ, ε, ζ}` under its exact validity condition. -/
theorem exists_traceGroup_dim3_OEE_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .E 1, .E 1]) (BlockIdx [.O 1, .E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .E 1, .E 1] M) :
    ∃ (α β γ ε ζ : F) (g : GL (BlockIdx [.O 1, .E 1, .E 1]) F),
      ((α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) ∧
      g ∈ traceGroup F iRoot [.O 1, .E 1, .E 1] ∧
      traceAction g M =
        (dim3A36Matrix F α β γ ε ζ).submatrix blockIdxOEE.symm blockIdxOEE.symm := by
  by_cases h10 : M (blockIdxOEE 1) (blockIdxOEE 0) = 0
  · obtain ⟨hd0, _, _⟩ := diag_OEE hM
    have h20 : M (blockIdxOEE 2) (blockIdxOEE 0) ≠ 0 := by
      obtain ⟨i, hi⟩ := isBlockTraceMatrix_finThree_col_ne_zero dO dE dE hM 0
      fin_cases i <;> [exact (hi hd0).elim; exact (hi h10).elim; exact hi]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hσ : ∀ k, ([.O 1, .E 1, .E 1] : List CanonicalRankOneType).get (σ k) =
        [.O 1, .E 1, .E 1].get k := fun k ↦ by fin_cases k <;> rfl
    have hp : permBlockGL3 (F := F) σ hσ ∈ traceGroup F iRoot [.O 1, .E 1, .E 1] :=
      blockPermSubgroup_le_traceGroup F iRoot _ (mem_blockPermSubgroup_iff.mpr ⟨σ, hσ, rfl⟩)
    obtain ⟨α, β, γ, ε, ζ, g, hval, hg, hact⟩ := exists_traceGroup_dim3A36_of_nz10
      (traceAction_mem_isBlockTraceMatrix hM hp) (by rw [traceAction_permBlockGL3_e]; exact h20)
    obtain ⟨g', hg', hact'⟩ := perm_conj_step hM σ hσ ⟨g, hg, hact⟩
    exact ⟨α, β, γ, ε, ζ, g', hval, hg', hact'⟩
  · exact exists_traceGroup_dim3A36_of_nz10 hM h10

/-- Subcase `(O₁, E₁, E₁)`: every block-canonical matrix in `E(O₁, E₁, E₁)` gives an algebra
isomorphic to `A_{3,6}^{α, β, γ, ε, ζ}` under its exact validity condition. -/
theorem nonempty_algEquiv_dim3_OEE_of_isBlockTraceMatrix {F : Type*} [Field F] [IsAlgClosed F]
    {iRoot : F} {M : Matrix (BlockIdx [.O 1, .E 1, .E 1]) (BlockIdx [.O 1, .E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.O 1, .E 1, .E 1] M) :
    ∃ α β γ ε ζ : F, ((α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) ∧
      Nonempty (colOfMatrix M ≃ₙₐ[F] dim3A36Alg F α β γ ε ζ) :=
  let ⟨α, β, γ, ε, ζ, _, hval, hg, hact⟩ := exists_traceGroup_dim3_OEE_of_isBlockTraceMatrix hM
  ⟨α, β, γ, ε, ζ, hval, algEquiv_submatrix3_of_traceAction dO dE dE hM hg hact⟩

/-- Subcase `(E₁, E₁, E₁)`: every block-canonical matrix in `E(E₁, E₁, E₁)` equals
`dim3A37Matrix F α β γ ε ζ ξ` with `Dim3A37Valid α β γ ε ζ ξ`. -/
theorem eq_dim3A37_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 1, .E 1, .E 1]) (BlockIdx [.E 1, .E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 1, .E 1, .E 1] M) :
    ∃ α β γ ε ζ ξ : F, Dim3A37Valid α β γ ε ζ ξ ∧ M =
      (dim3A37Matrix F α β γ ε ζ ξ).submatrix blockIdxEEE.symm blockIdxEEE.symm := by
  have hd := (isBlockTraceMatrix_iff.mp hM).1
  have hd0 : M (blockIdxEEE 0) (blockIdxEEE 0) = 1 := (hd 0 _ _).trans (by simp)
  have hd1 : M (blockIdxEEE 1) (blockIdxEEE 1) = 1 := (hd 1 _ _).trans (by simp)
  have hd2 : M (blockIdxEEE 2) (blockIdxEEE 2) = 1 := (hd 2 _ _).trans (by simp)
  have hEq : M = (dim3A37Matrix F (M (blockIdxEEE 0) (blockIdxEEE 1))
      (M (blockIdxEEE 0) (blockIdxEEE 2)) (M (blockIdxEEE 1) (blockIdxEEE 0))
      (M (blockIdxEEE 1) (blockIdxEEE 2)) (M (blockIdxEEE 2) (blockIdxEEE 0))
      (M (blockIdxEEE 2) (blockIdxEEE 1))).submatrix blockIdxEEE.symm blockIdxEEE.symm :=
    ext_blockIdx_finThree dE dE dE fun i j ↦ by
      rw [Matrix.submatrix_apply, blockIdxEEE.symm_apply_apply, blockIdxEEE.symm_apply_apply]
      fin_cases i <;> fin_cases j <;> simp [hd0, hd1, hd2]
  exact ⟨_, _, _, _, _, _, (isBlockTraceMatrix_dim3A37_iff iRoot _ _ _ _ _ _).mp (hEq ▸ hM), hEq⟩

/-- Subcase `(E₁, E₁, E₁)`: every block-canonical matrix in `E(E₁, E₁, E₁)` gives an algebra
isomorphic to `A_{3,7}^{α, β, γ, ε, ζ, ξ}` with `Dim3A37Valid α β γ ε ζ ξ`. -/
theorem nonempty_algEquiv_dim3_EEE_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    {M : Matrix (BlockIdx [.E 1, .E 1, .E 1]) (BlockIdx [.E 1, .E 1, .E 1]) F}
    (hM : IsBlockTraceMatrix F iRoot [.E 1, .E 1, .E 1] M) :
    ∃ α β γ ε ζ ξ : F, Dim3A37Valid α β γ ε ζ ξ ∧
      Nonempty (colOfMatrix M ≃ₙₐ[F] dim3A37Alg F α β γ ε ζ ξ) :=
  let ⟨α, β, γ, ε, ζ, ξ, hval, hEq⟩ := eq_dim3A37_of_isBlockTraceMatrix hM
  ⟨α, β, γ, ε, ζ, ξ, hval, ⟨hEq ▸ colOfMatrixSubmatrixEquiv blockIdxEEE.symm _⟩⟩

/-! ### 4. Combined classification for `δ(A) = (1, 1, 1)` -/

/-- Any algebra with `δ`-index `[1, 1, 1]` has `Δ`-trace in
`{[O₁, O₁, O₁], [O₁, O₁, E₁], [O₁, E₁, E₁], [E₁, E₁, E₁]}`. -/
theorem deltaTrace_of_deltaIndex_111 {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hδ : deltaIndex F A = [1, 1, 1]) :
    deltaTrace F A = [.O 1, .O 1, .O 1] ∨ deltaTrace F A = [.O 1, .O 1, .E 1] ∨
      deltaTrace F A = [.O 1, .E 1, .E 1] ∨ deltaTrace F A = [.E 1, .E 1, .E 1] := by
  have hmap := deltaTrace_map_dim F A; rw [hδ] at hmap
  have hsort := deltaTrace_sorted F A
  have hval : ∀ t ∈ deltaTrace F A, t.IsValid := fun _ ht ↦ isValid_of_mem_deltaTrace ht
  match h : deltaTrace F A with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [h] at hmap
  | [t₀, t₁, t₂] =>
    rw [h] at hmap hsort
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
    rcases hmap with ⟨hd0, hd1, hd2⟩
    have hv0 := hval t₀ (by simp [h]); have hv1 := hval t₁ (by simp [h])
    have hv2 := hval t₂ (by simp [h])
    have h01 : rankOneTypeGE t₀ t₁ := (List.pairwise_cons.mp hsort).1 t₁ (by simp)
    have h12 : rankOneTypeGE t₁ t₂ :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 t₂ (by simp)
    cases t₀ <;> cases t₁ <;> cases t₂ <;>
      simp only [CanonicalRankOneType.dim_O, CanonicalRankOneType.dim_E,
        CanonicalRankOneType.dim_I] at hd0 hd1 hd2 <;>
      subst hd0 <;> subst hd1 <;> subst hd2 <;>
      simp only [CanonicalRankOneType.isValid_O, CanonicalRankOneType.isValid_E,
        CanonicalRankOneType.isValid_I] at hv0 hv1 hv2 <;>
      (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
             | exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd h01 (by decide)
             | exact absurd h12 (by decide) | omega)

/-- Every non-degenerate evolution algebra `A` with `δ(A) = (1, 1, 1)` over an algebraically
closed field `F` of characteristic `≠ 2` is isomorphic to one of the seven canonical families
`A_{3,1}`–`A_{3,7}` under their exact parameter validity conditions. -/
theorem dim3_delta111_classification {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hδ : deltaIndex F A = [1, 1, 1]) :
    (deltaTrace F A = [.O 1, .O 1, .O 1] ∧
      ((∃ α β γ : F, Nonempty (A ≃ₙₐ[F] dim3A31Alg F α β γ)) ∨
       (∃ α : F, α ≠ 0 ∧ Nonempty (A ≃ₙₐ[F] dim3A32Alg F α)))) ∨
    (deltaTrace F A = [.O 1, .O 1, .E 1] ∧
      ((∃ α β γ ε : F, ((α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) ∧
          Nonempty (A ≃ₙₐ[F] dim3A33Alg F α β γ ε)) ∨
       (∃ α β γ : F, (α ≠ β ∨ γ ≠ 0) ∧ Nonempty (A ≃ₙₐ[F] dim3A34Alg F α β γ)) ∨
       (∃ α β : F, Nonempty (A ≃ₙₐ[F] dim3A35Alg F α β)))) ∨
    (deltaTrace F A = [.O 1, .E 1, .E 1] ∧
      (∃ α β γ ε ζ : F, ((α ≠ 0 ∨ ε ≠ ζ) ∧ (β ≠ 0 ∨ γ * ε ≠ 1) ∧ (β ≠ α * γ ∨ γ * ζ ≠ 1)) ∧
        Nonempty (A ≃ₙₐ[F] dim3A36Alg F α β γ ε ζ))) ∨
    (deltaTrace F A = [.E 1, .E 1, .E 1] ∧
      (∃ α β γ ε ζ ξ : F, Dim3A37Valid α β γ ε ζ ξ ∧
        Nonempty (A ≃ₙₐ[F] dim3A37Alg F α β γ ε ζ ξ))) := by
  obtain ⟨iRoot, hi⟩ := exists_sq_eq_neg_one (F := F)
  rcases deltaTrace_of_deltaIndex_111 hδ with hτ | hτ | hτ | hτ
  · obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
    rcases nonempty_algEquiv_dim3_OOO_of_isBlockTraceMatrix hM with
      ⟨α, β, γ, ⟨φ⟩⟩ | ⟨α, hα, ⟨φ⟩⟩
    · exact Or.inl ⟨hτ, Or.inl ⟨α, β, γ, ⟨(equivColOfMatrix b hb).trans φ⟩⟩⟩
    · exact Or.inl ⟨hτ, Or.inr ⟨α, hα, ⟨(equivColOfMatrix b hb).trans φ⟩⟩⟩
  · obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
    rcases nonempty_algEquiv_dim3_OOE_of_isBlockTraceMatrix hM with
      ⟨α, β, γ, ε, hval, ⟨φ⟩⟩ | ⟨α, β, γ, hval, ⟨φ⟩⟩ | ⟨α, β, ⟨φ⟩⟩
    · exact Or.inr (Or.inl ⟨hτ, Or.inl ⟨α, β, γ, ε, hval, ⟨(equivColOfMatrix b hb).trans φ⟩⟩⟩)
    · exact Or.inr (Or.inl ⟨hτ, Or.inr (Or.inl ⟨α, β, γ, hval,
        ⟨(equivColOfMatrix b hb).trans φ⟩⟩)⟩)
    · exact Or.inr (Or.inl ⟨hτ, Or.inr (Or.inr ⟨α, β, ⟨(equivColOfMatrix b hb).trans φ⟩⟩)⟩)
  · obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
    obtain ⟨α, β, γ, ε, ζ, hval, ⟨φ⟩⟩ := nonempty_algEquiv_dim3_OEE_of_isBlockTraceMatrix hM
    exact Or.inr (Or.inr (Or.inl ⟨hτ, α, β, γ, ε, ζ, hval, ⟨(equivColOfMatrix b hb).trans φ⟩⟩))
  · obtain ⟨b, _, hb, hM, _⟩ := exists_blockStructureMatrix_of_deltaTrace hchar hi hEvo hnd hτ
    obtain ⟨α, β, γ, ε, ζ, ξ, hval, ⟨φ⟩⟩ := nonempty_algEquiv_dim3_EEE_of_isBlockTraceMatrix hM
    exact Or.inr (Or.inr (Or.inr ⟨hτ, α, β, γ, ε, ζ, ξ, hval, ⟨(equivColOfMatrix b hb).trans φ⟩⟩))

/-! ### 5. Family separations, orbit characterizations, and basis-permutation erratum disproof -/

private theorem ooe_perm_fixes_two {F : Type*} [Field F] {M M' : Matrix (Fin 3) (Fin 3) F}
    {σ : Equiv.Perm (Fin 3)} {c : Fin 3 → F} (hc : ∀ k, c k ≠ 0)
    (hact : ∀ i j, c i * M i j = (c j) ^ 2 * M' (σ i) (σ j))
    (hM2 : M 2 2 = 1) (hM'0 : M' 0 0 = 0) (hM'1 : M' 1 1 = 0) : σ 2 = 2 := by
  have h := hact 2 2; rw [hM2, mul_one] at h
  have hnz : M' (σ 2) (σ 2) ≠ 0 := fun h0 ↦ hc 2 (by rw [h0, mul_zero] at h; exact h)
  generalize hk : σ 2 = k at hnz ⊢
  fin_cases k <;> [exact (hnz hM'0).elim; exact (hnz hM'1).elim; rfl]
private theorem isEmpty_ooe_row2_all_one {F : Type*} [Field F] {M M' : Matrix (Fin 3) (Fin 3) F}
    (hM : IsBlockTraceMatrix F 0 [.O 1, .O 1, .E 1]
      (M.submatrix blockIdxOOE.symm blockIdxOOE.symm))
    (hM' : IsBlockTraceMatrix F 0 [.O 1, .O 1, .E 1]
      (M'.submatrix blockIdxOOE.symm blockIdxOOE.symm))
    (h1 : ∀ j : Fin 3, M 2 j = 1) (h0 : M' 2 0 = 0) (h00 : M' 0 0 = 0) (h11 : M' 1 1 = 0) :
    IsEmpty (colOfMatrix M ≃ₙₐ[F] colOfMatrix M') := ⟨fun φ ↦ by
  obtain ⟨σ, c, hc, hact⟩ := monomial_equiv_of_algEquiv_finThree dO dO dE dO dO dE
    (by simp) (by simp) hM hM' φ
  have h20 := hact 2 (σ.symm 0)
  rw [ooe_perm_fixes_two hc hact (h1 2) h00 h11, σ.apply_symm_apply, h1, h0, mul_one,
    mul_zero] at h20
  exact hc 2 h20⟩

/-- `A_{3,1}^{α, β, γ}` and `A_{3,2}^{α'}` (`α' ≠ 0`) are non-isomorphic over every field `F`:
`A_{3,2}^{α'}` has a zero row, whereas every row of `A_{3,1}^{α, β, γ}` is nonzero. -/
theorem isEmpty_algEquiv_dim3A31_dim3A32 {F : Type*} [Field F] (α β γ : F) {α' : F}
    (hα' : α' ≠ 0) : IsEmpty (dim3A31Alg F α β γ ≃ₙₐ[F] dim3A32Alg F α') := ⟨fun φ ↦ by
  obtain ⟨σ, c, hc, hact⟩ := monomial_equiv_of_algEquiv_finThree dO dO dO dO dO dO
    (by simp) (by simp) (isBlockTraceMatrix_dim3A31 0 α β γ)
    ((isBlockTraceMatrix_dim3A32_iff 0 α').mpr hα') φ
  have hrow0 (j : Fin 3) : dim3A31Matrix F α β γ (σ.symm 0) j = 0 := by
    have h := hact (σ.symm 0) j; rw [σ.apply_symm_apply] at h
    have h0 : dim3A32Matrix F α' 0 (σ j) = 0 := by simp
    rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left (hc (σ.symm 0))
  generalize hk : σ.symm 0 = k at hrow0
  fin_cases k <;> [exact one_ne_zero (α := F) (by simpa using hrow0 1);
    exact one_ne_zero (α := F) (by simpa using hrow0 2);
    exact one_ne_zero (α := F) (by simpa using hrow0 0)]⟩

/-- `A_{3,3}^{α, β, γ, ε}` and `A_{3,4}^{α', β', γ'}` are non-isomorphic over every field `F`. -/
theorem isEmpty_algEquiv_dim3A33_dim3A34 {F : Type*} [Field F] {α β γ ε α' β' γ' : F}
    (h3 : (α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) (h4 : α' ≠ β' ∨ γ' ≠ 0) :
    IsEmpty (dim3A33Alg F α β γ ε ≃ₙₐ[F] dim3A34Alg F α' β' γ') :=
  isEmpty_ooe_row2_all_one ((isBlockTraceMatrix_dim3A33_iff 0 α β γ ε).mpr h3)
    ((isBlockTraceMatrix_dim3A34_iff 0 α' β' γ').mpr h4) (fun _ ↦ by simp) (by simp) (by simp)
    (by simp)

/-- `A_{3,3}^{α, β, γ, ε}` and `A_{3,5}^{α', β'}` are non-isomorphic over every field `F`. -/
theorem isEmpty_algEquiv_dim3A33_dim3A35 {F : Type*} [Field F] {α β γ ε : F}
    (h3 : (α ≠ 0 ∨ γ ≠ 0) ∧ (β ≠ 0 ∨ ε ≠ γ) ∧ (β ≠ α ∨ ε ≠ 0)) (α' β' : F) :
    IsEmpty (dim3A33Alg F α β γ ε ≃ₙₐ[F] dim3A35Alg F α' β') :=
  isEmpty_ooe_row2_all_one ((isBlockTraceMatrix_dim3A33_iff 0 α β γ ε).mpr h3)
    (isBlockTraceMatrix_dim3A35 0 α' β') (fun _ ↦ by simp) (by simp) (by simp) (by simp)

/-- `A_{3,4}^{α, β, γ}` and `A_{3,5}^{α', β'}` are non-isomorphic over every field `F`. -/
theorem isEmpty_algEquiv_dim3A34_dim3A35 {F : Type*} [Field F] {α β γ : F}
    (h4 : α ≠ β ∨ γ ≠ 0) (α' β' : F) :
    IsEmpty (dim3A34Alg F α β γ ≃ₙₐ[F] dim3A35Alg F α' β') := ⟨fun φ ↦ by
  obtain ⟨σ, c, hc, hact⟩ := monomial_equiv_of_algEquiv_finThree dO dO dE dO dO dE
    (by simp) (by simp) ((isBlockTraceMatrix_dim3A34_iff 0 α β γ).mpr h4)
    (isBlockTraceMatrix_dim3A35 0 α' β') φ
  have hσ2 := ooe_perm_fixes_two hc hact (by simp) (by simp) (by simp)
  have hne : σ 1 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans hσ2.symm)) (by decide)
  have h21 := hact 2 1; rw [hσ2] at h21
  have hz : dim3A35Matrix F α' β' 2 (σ 1) = 0 := by
    generalize hk : σ 1 = k at hne ⊢; fin_cases k <;> simp at hne ⊢
  have h1 : dim3A34Matrix F α β γ 2 1 = 1 := by simp
  rw [h1, hz, mul_one, mul_zero] at h21; exact hc 2 h21⟩

/-- Explicit isomorphism `A_{3,6}^{α, β, γ, ε, ζ} ≃ₙₐ[R] A_{3,6}^{-α, -β, γ, ε, ζ}` induced by
`diag(-1, 1, 1)`. -/
def dim3A36AlgNegEquiv (R : Type*) [CommRing R] (α β γ ε ζ : R) :
    dim3A36Alg R α β γ ε ζ ≃ₙₐ[R] dim3A36Alg R (-α) (-β) γ ε ζ where
  toFun x i := if i = 0 then -x 0 else x i
  invFun y i := if i = 0 then -y 0 else y i
  left_inv _ := funext fun i ↦ by fin_cases i <;> simp
  right_inv _ := funext fun i ↦ by fin_cases i <;> simp
  map_add' x y := funext fun i ↦ by
    change (if i = 0 then -(x + y) 0 else (x + y) i) =
      (if i = 0 then -x 0 else x i) + (if i = 0 then -y 0 else y i)
    rw [colOfMatrix_add_apply, colOfMatrix_add_apply]; fin_cases i <;> [(simp; ring); simp; simp]
  map_smul' r x := funext fun i ↦ by
    change (if i = 0 then -(r • x) 0 else (r • x) i) = r * (if i = 0 then -x 0 else x i)
    rw [colOfMatrix_smul_apply, colOfMatrix_smul_apply]; fin_cases i <;> simp
  map_mul' x y := funext fun i ↦ by
    change (if i = 0 then -(x * y) 0 else (x * y) i) =
      ∑ j : Fin 3, dim3A36Matrix R (-α) (-β) γ ε ζ i j *
        ((if j = 0 then -x 0 else x j) * (if j = 0 then -y 0 else y j))
    rw [colOfMatrix_mul_apply, colOfMatrix_mul_apply]
    fin_cases i <;> [(simp [Fin.sum_univ_three]; ring); simp [Fin.sum_univ_three];
      simp [Fin.sum_univ_three]]
@[simp, grind =] theorem dim3A36AlgNegEquiv_apply {R : Type*} [CommRing R] (α β γ ε ζ : R)
    (x : dim3A36Alg R α β γ ε ζ) (i : Fin 3) :
    dim3A36AlgNegEquiv R α β γ ε ζ x i = if i = 0 then -x 0 else x i := (rfl)
@[simp, grind =] theorem dim3A36AlgNegEquiv_symm_apply {R : Type*} [CommRing R] (α β γ ε ζ : R)
    (y : dim3A36Alg R (-α) (-β) γ ε ζ) (i : Fin 3) :
    (dim3A36AlgNegEquiv R α β γ ε ζ).symm y i = if i = 0 then -y 0 else y i := (rfl)

/-- Every `A_{3,6}^{α, β, γ, ε, ζ}` is isomorphic to `A_{3,6}^{-α, -β, γ, ε, ζ}`. -/
theorem nonempty_algEquiv_dim3A36_neg (F : Type*) [Field F] (α β γ ε ζ : F) :
    Nonempty (dim3A36Alg F α β γ ε ζ ≃ₙₐ[F] dim3A36Alg F (-α) (-β) γ ε ζ) :=
  ⟨dim3A36AlgNegEquiv F α β γ ε ζ⟩

/-- Exact isomorphism criterion for `A_{3,7}` over every field `F`: two valid `A_{3,7}` algebras
are isomorphic iff their structure matrices are conjugate by a permutation `σ ∈ S₃`. -/
theorem nonempty_algEquiv_dim3A37_iff {F : Type*} [Field F]
    {α β γ ε ζ ξ α' β' γ' ε' ζ' ξ' : F}
    (h : Dim3A37Valid α β γ ε ζ ξ) (h' : Dim3A37Valid α' β' γ' ε' ζ' ξ') :
    Nonempty (dim3A37Alg F α β γ ε ζ ξ ≃ₙₐ[F] dim3A37Alg F α' β' γ' ε' ζ' ξ') ↔
      ∃ σ : Equiv.Perm (Fin 3),
        dim3A37Matrix F α' β' γ' ε' ζ' ξ' =
          (dim3A37Matrix F α β γ ε ζ ξ).submatrix σ.symm σ.symm := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨σ, hM⟩ ↦
    ⟨(hM ▸ colOfMatrixSubmatrixEquiv σ.symm (dim3A37Matrix F α β γ ε ζ ξ)).symm⟩⟩
  obtain ⟨σ, c, hc, hact⟩ := monomial_equiv_of_algEquiv_finThree dE dE dE dE dE dE
    (by simp) (by simp) ((isBlockTraceMatrix_dim3A37_iff 0 α β γ ε ζ ξ).mpr h)
    ((isBlockTraceMatrix_dim3A37_iff 0 α' β' γ' ε' ζ' ξ').mpr h') φ
  have hc1 (k : Fin 3) : c k = 1 := by
    have hk := hact k k
    have hd1 : dim3A37Matrix F α β γ ε ζ ξ k k = 1 := by fin_cases k <;> simp
    have hd2 : dim3A37Matrix F α' β' γ' ε' ζ' ξ' (σ k) (σ k) = 1 := by
      generalize σ k = m; fin_cases m <;> simp
    rw [hd1, hd2, mul_one, mul_one, sq] at hk
    exact mul_left_cancel₀ (hc k) (by simpa [mul_one] using hk.symm)
  refine ⟨σ, ?_⟩; ext i j
  have hij := hact (σ.symm i) (σ.symm j)
  rw [hc1, hc1, one_mul, one_pow, one_mul, σ.apply_symm_apply, σ.apply_symm_apply] at hij
  exact hij.symm

/-- Over every field `F` of characteristic `≠ 2`, `A_{3,6}^{1, 0, 0, 1, 1}` and
`A_{3,6}^{-1, 0, 0, 1, 1}` are valid `E(O₁, E₁, E₁)` algebras with `δ = (1, 1, 1)` that are
isomorphic via `diag(-1, 1, 1)`, yet admit no algebra isomorphism permuting the standard basis. -/
theorem dim3_a36_non_perm_equiv_of_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (1 : F) ≠ -1 ∧
      NonAssocAlgebra.IsNonDegenerate F (dim3A36Alg F 1 0 0 1 1) ∧
      NonAssocAlgebra.IsNonDegenerate F (dim3A36Alg F (-1) 0 0 1 1) ∧
      Module.finrank F (dim3A36Alg F 1 0 0 1 1) = 3 ∧
      Module.finrank F (dim3A36Alg F (-1) 0 0 1 1) = 3 ∧
      deltaTrace F (dim3A36Alg F 1 0 0 1 1) = [.O 1, .E 1, .E 1] ∧
      deltaTrace F (dim3A36Alg F (-1) 0 0 1 1) = [.O 1, .E 1, .E 1] ∧
      deltaIndex F (dim3A36Alg F 1 0 0 1 1) = [1, 1, 1] ∧
      deltaIndex F (dim3A36Alg F (-1) 0 0 1 1) = [1, 1, 1] ∧
      Nonempty (dim3A36Alg F 1 0 0 1 1 ≃ₙₐ[F] dim3A36Alg F (-1) 0 0 1 1) ∧
      ∀ (φ : dim3A36Alg F 1 0 0 1 1 ≃ₙₐ[F] dim3A36Alg F (-1) 0 0 1 1) (π : Equiv.Perm (Fin 3)),
        ¬ ∀ i : Fin 3, φ (colStdBasis (dim3A36Matrix F 1 0 0 1 1) i) =
          colStdBasis (dim3A36Matrix F (-1) 0 0 1 1) (π i) := by
  have h1ne : (1 : F) ≠ -1 := fun h ↦ hchar (neg_one_eq_one_iff.mp h.symm)
  have hv1 : ((1 : F) ≠ 0 ∨ (1 : F) ≠ 1) ∧ ((0 : F) ≠ 0 ∨ (0 : F) * 1 ≠ 1) ∧
      ((0 : F) ≠ 1 * 0 ∨ (0 : F) * 1 ≠ 1) :=
    ⟨Or.inl one_ne_zero, Or.inr (by simp), Or.inr (by simp)⟩
  have hv2 : ((-1 : F) ≠ 0 ∨ (1 : F) ≠ 1) ∧ ((0 : F) ≠ 0 ∨ (0 : F) * 1 ≠ 1) ∧
      ((0 : F) ≠ (-1) * 0 ∨ (0 : F) * 1 ≠ 1) :=
    ⟨Or.inl (neg_ne_zero.mpr one_ne_zero), Or.inr (by simp), Or.inr (by simp)⟩
  have hneg : Nonempty (dim3A36Alg F 1 0 0 1 1 ≃ₙₐ[F] dim3A36Alg F (-1) 0 0 1 1) := by
    have h := nonempty_algEquiv_dim3A36_neg F 1 0 0 1 1; rw [neg_zero] at h; exact h
  refine ⟨h1ne, isNonDegenerate_dim3A36Alg F 1 0 0 1 1, isNonDegenerate_dim3A36Alg F (-1) 0 0 1 1,
    finrank_dim3A36Alg F 1 0 0 1 1, finrank_dim3A36Alg F (-1) 0 0 1 1,
    deltaTrace_dim3A36Alg hv1, deltaTrace_dim3A36Alg hv2,
    deltaIndex_dim3A36Alg hv1, deltaIndex_dim3A36Alg hv2, hneg, fun φ π hπ ↦ ?_⟩
  let M₁ := dim3A36Matrix F 1 0 0 1 1; let M₂ := dim3A36Matrix F (-1) 0 0 1 1
  have hentry (i j : Fin 3) : M₁ i j = M₂ (π i) (π j) := by
    have h1 := congrFun (map_mul φ (colStdBasis M₁ j) (colStdBasis M₁ j)) (π i)
    rw [colStdBasis_mul_self_eq_sum, map_sum, colOfMatrix_sum_apply, Finset.sum_eq_single i] at h1
    · rw [map_smul, colOfMatrix_smul_apply, hπ i, hπ j, colStdBasis_apply,
        colStdBasis_mul_self_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one] at h1
      exact h1
    · intro r _ hri
      rw [map_smul, colOfMatrix_smul_apply, hπ r, colStdBasis_apply]
      simp [π.injective.ne hri.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hπ0 : π 0 = 0 := by
    have hz : M₂ (π 0) (π 0) = 0 := by simpa [M₁] using (hentry 0 0).symm
    generalize hk : π 0 = k at hz ⊢; fin_cases k <;> simp [M₂] at hz ⊢
  have h01 := hentry 0 1; rw [hπ0] at h01
  have hne : π 1 ≠ 0 := fun h ↦ absurd (π.injective (h.trans hπ0.symm)) (by decide)
  generalize hk : π 1 = k at h01 hne
  fin_cases k
  · exact hne rfl
  · exact h1ne (by simpa [M₁, M₂] using h01)
  · simp [M₁, M₂] at h01

/-- Concrete counterexample over the algebraically closed characteristic-zero field
`AlgebraicClosure ℚ` showing that distinct `A_{3,6}` representatives can be isomorphic without any
basis-permuting algebra isomorphism. -/
theorem dim3_case111_literal_L1505_false :
    let F := AlgebraicClosure ℚ
    IsAlgClosed F ∧ CharZero F ∧ (1 : F) ≠ -1 ∧
      NonAssocAlgebra.IsNonDegenerate F (dim3A36Alg F 1 0 0 1 1) ∧
      NonAssocAlgebra.IsNonDegenerate F (dim3A36Alg F (-1) 0 0 1 1) ∧
      Module.finrank F (dim3A36Alg F 1 0 0 1 1) = 3 ∧
      Module.finrank F (dim3A36Alg F (-1) 0 0 1 1) = 3 ∧
      deltaTrace F (dim3A36Alg F 1 0 0 1 1) = [.O 1, .E 1, .E 1] ∧
      deltaTrace F (dim3A36Alg F (-1) 0 0 1 1) = [.O 1, .E 1, .E 1] ∧
      deltaIndex F (dim3A36Alg F 1 0 0 1 1) = [1, 1, 1] ∧
      deltaIndex F (dim3A36Alg F (-1) 0 0 1 1) = [1, 1, 1] ∧
      Nonempty (dim3A36Alg F 1 0 0 1 1 ≃ₙₐ[F] dim3A36Alg F (-1) 0 0 1 1) ∧
      ∀ (φ : dim3A36Alg F 1 0 0 1 1 ≃ₙₐ[F] dim3A36Alg F (-1) 0 0 1 1) (π : Equiv.Perm (Fin 3)),
        ¬ ∀ i : Fin 3, φ (colStdBasis (dim3A36Matrix F 1 0 0 1 1) i) =
          colStdBasis (dim3A36Matrix F (-1) 0 0 1 1) (π i) := by
  let F := AlgebraicClosure ℚ
  exact ⟨inferInstance, inferInstance,
    dim3_a36_non_perm_equiv_of_ne_two (by rw [ringChar.eq_zero]; decide)⟩

end Papers.arxiv_2303_00862
