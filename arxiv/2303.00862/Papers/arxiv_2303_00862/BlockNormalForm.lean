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

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.DeltaTrace
public import Papers.arxiv_2303_00862.RankOneOrder

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# Block-Canonical Normal Form for Non-Degenerate Evolution Algebras

Formalization of Theorem `\label{res}` from Calderón Martín, Fernández Ouaridi, and Kaygorodov,
*Non-degenerate evolution algebras* (`arXiv:2303.00862v1`, Section 2, lines 601–642), together with
the canonical block-trace predicate `IsBlockTraceMatrix` and recovery of `deltaTrace` from a block
structure matrix, proved under standard Lean axioms.

## Main declarations

- **Block indices and predicates**: `BlockIdx`, `HasRepeatedBlockCols`,
  `hasRepeatedBlockCols_def`, `hasRepeatedBlockCols_iff`, `IsBlockTraceMatrix`,
  `isBlockTraceMatrix_def`, `isBlockTraceMatrix_iff`
- **Block subspace decomposition**: `blockSubmodule`, `blockSubmodule_isInternal`,
  `isStandardDecomp_blockSubmodule`, `assocAlgEquivBlockToAlg`
- **Normal form and `Δ`-trace recovery**: `deltaTrace_colOfMatrix_of_isBlockTraceMatrix`,
  `exists_blockStructureMatrix_of_deltaTrace`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 2, lines 601–642):
  - Theorem `\label{res}` (lines 601–642): `IsBlockTraceMatrix`,
    `exists_blockStructureMatrix_of_deltaTrace`, `deltaTrace_colOfMatrix_of_isBlockTraceMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### Block-canonical normal form -/

section BlockNormalForm

/-- Sigma index type `Σ k : Fin τ.length, Fin (τ.get k).dim` of a block structure matrix
corresponding to a trace list `τ`. -/
abbrev BlockIdx (τ : List CanonicalRankOneType) : Type :=
  Σ k : Fin τ.length, Fin (τ.get k).dim

/-- A matrix `M` indexed by `BlockIdx τ` has repeated columns within every block `k`. -/
def HasRepeatedBlockCols {R : Type*} {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) R) : Prop :=
  ∀ (p : BlockIdx τ) (k : Fin τ.length) (j₁ j₂ : Fin (τ.get k).dim), M p ⟨k, j₁⟩ = M p ⟨k, j₂⟩

theorem hasRepeatedBlockCols_def {R : Type*} {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) R) :
    HasRepeatedBlockCols M =
      ∀ (p : BlockIdx τ) (k : Fin τ.length) (j₁ j₂ : Fin (τ.get k).dim),
        M p ⟨k, j₁⟩ = M p ⟨k, j₂⟩ := (rfl)

@[simp, grind =] theorem hasRepeatedBlockCols_iff {R : Type*} {τ : List CanonicalRankOneType}
    {M : Matrix (BlockIdx τ) (BlockIdx τ) R} :
    HasRepeatedBlockCols M ↔
      ∀ (p : BlockIdx τ) (k : Fin τ.length) (j₁ j₂ : Fin (τ.get k).dim),
        M p ⟨k, j₁⟩ = M p ⟨k, j₂⟩ := (Iff.rfl)

/-- Canonical block-form predicate for structure matrices of algebras in `E(τ)`:
(1) the `k`-th diagonal block equals `(τ.get k).toMatrix F iRoot`;
(2) all columns within each block `k` are identical;
(3) `colOfMatrix M` is non-degenerate; and
(4) distinct block-column vectors span two-dimensional subspaces. -/
def IsBlockTraceMatrix (F : Type*) [Field F] (iRoot : F) (τ : List CanonicalRankOneType)
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F) : Prop :=
  (∀ (k : Fin τ.length) (i j : Fin (τ.get k).dim),
    M ⟨k, i⟩ ⟨k, j⟩ = (τ.get k).toMatrix F iRoot i j) ∧
  HasRepeatedBlockCols M ∧
  NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) ∧
  (∀ (k₁ k₂ : Fin τ.length), k₁ ≠ k₂ → ∀ (j₁ : Fin (τ.get k₁).dim) (j₂ : Fin (τ.get k₂).dim),
    Module.finrank F (Submodule.span F
      {colStdBasis M ⟨k₁, j₁⟩ * colStdBasis M ⟨k₁, j₁⟩,
       colStdBasis M ⟨k₂, j₂⟩ * colStdBasis M ⟨k₂, j₂⟩}) = 2)

theorem isBlockTraceMatrix_def (F : Type*) [Field F] (iRoot : F) (τ : List CanonicalRankOneType)
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F) :
    IsBlockTraceMatrix F iRoot τ M =
      ((∀ (k : Fin τ.length) (i j : Fin (τ.get k).dim),
          M ⟨k, i⟩ ⟨k, j⟩ = (τ.get k).toMatrix F iRoot i j) ∧
        HasRepeatedBlockCols M ∧
        NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) ∧
        (∀ (k₁ k₂ : Fin τ.length), k₁ ≠ k₂ →
          ∀ (j₁ : Fin (τ.get k₁).dim) (j₂ : Fin (τ.get k₂).dim),
            Module.finrank F (Submodule.span F
              {colStdBasis M ⟨k₁, j₁⟩ * colStdBasis M ⟨k₁, j₁⟩,
               colStdBasis M ⟨k₂, j₂⟩ * colStdBasis M ⟨k₂, j₂⟩}) = 2)) := (rfl)

@[simp, grind =] theorem isBlockTraceMatrix_iff {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F} :
    IsBlockTraceMatrix F iRoot τ M ↔
      (∀ (k : Fin τ.length) (i j : Fin (τ.get k).dim),
          M ⟨k, i⟩ ⟨k, j⟩ = (τ.get k).toMatrix F iRoot i j) ∧
        HasRepeatedBlockCols M ∧
        NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) ∧
        (∀ (k₁ k₂ : Fin τ.length), k₁ ≠ k₂ →
          ∀ (j₁ : Fin (τ.get k₁).dim) (j₂ : Fin (τ.get k₂).dim),
            Module.finrank F (Submodule.span F
              {colStdBasis M ⟨k₁, j₁⟩ * colStdBasis M ⟨k₁, j₁⟩,
               colStdBasis M ⟨k₂, j₂⟩ * colStdBasis M ⟨k₂, j₂⟩}) = 2) := (Iff.rfl)

/-- Canonical block-subspace decomposition `E_k = span {e_{k,j}}` of `colOfMatrix M`. -/
noncomputable def blockSubmodule {F : Type*} [Field F] {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F) (k : Fin τ.length) :
    Submodule F (colOfMatrix M) :=
  Submodule.span F (Set.range fun j : Fin (τ.get k).dim ↦ colStdBasis M ⟨k, j⟩)

theorem blockSubmodule_def {F : Type*} [Field F] {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F) (k : Fin τ.length) :
    blockSubmodule M k =
      Submodule.span F (Set.range fun j : Fin (τ.get k).dim ↦ colStdBasis M ⟨k, j⟩) := (rfl)

/-- The block subspaces `blockSubmodule M` form an internal direct sum of `colOfMatrix M`. -/
theorem blockSubmodule_isInternal {F : Type*} [Field F] {τ : List CanonicalRankOneType}
    (M : Matrix (BlockIdx τ) (BlockIdx τ) F) : DirectSum.IsInternal (blockSubmodule M) := by
  let b := colStdBasis M
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hEq : ∀ k : Fin τ.length, blockSubmodule M k =
      Submodule.span F (b '' {p : BlockIdx τ | p.1 = k}) := fun k ↦ by
    rw [blockSubmodule]; congr 1; ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨k, j⟩, rfl, hj⟩, fun ⟨⟨k', j⟩, hk, hj⟩ ↦ by subst hk; exact ⟨j, hj⟩⟩
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]; intro k
    have hle : (⨆ j ≠ k, blockSubmodule M j) ≤
        Submodule.span F (b '' {p : BlockIdx τ | p.1 ≠ k}) :=
      iSup₂_le fun j hjk ↦ by
        rw [hEq j]
        exact Submodule.span_mono <| Set.image_mono fun p (hp : p.1 = j) ↦ by
          simpa [hp] using hjk
    refine Disjoint.mono (le_of_eq (hEq k)) hle ?_
    exact b.linearIndependent.disjoint_span_image <|
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hp₂ hp₁
  · rw [iSup_congr hEq, ← Submodule.span_iUnion, ← Set.image_iUnion,
      show (⋃ k : Fin τ.length, {p : BlockIdx τ | p.1 = k}) = Set.univ from by
        ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨p.1, rfl⟩,
      Set.image_univ, b.span_eq]

/-- Under `IsBlockTraceMatrix F iRoot τ M` for a valid trace list `τ`, `blockSubmodule M` is a
standard extending evolution decomposition of `colOfMatrix M`. -/
theorem isStandardDecomp_blockSubmodule {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} (hval : ∀ t ∈ τ, t.IsValid)
    {M : Matrix (BlockIdx τ) (BlockIdx τ) F} (hM : IsBlockTraceMatrix F iRoot τ M) :
    IsStandardDecomp F (colOfMatrix M) (blockSubmodule M) := by
  rcases hM with ⟨_, hrep, hnd, hspan2⟩
  let b := colStdBasis M; have hb := isNaturalBasis_colStdBasis M
  have hpos : ∀ k : Fin τ.length, 0 < (τ.get k).dim := fun k ↦ (hval _ (List.get_mem τ k)).dim_pos
  have hsq_eq : ∀ (k : Fin τ.length) (j : Fin (τ.get k).dim),
      b ⟨k, j⟩ * b ⟨k, j⟩ = b ⟨k, ⟨0, hpos k⟩⟩ * b ⟨k, ⟨0, hpos k⟩⟩ := fun k j ↦
    funext fun p ↦ by rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply, hrep]
  have hmul_k : ∀ k : Fin τ.length,
      NonAssocAlgebra.mulSubmodule F (blockSubmodule M k) (blockSubmodule M k) =
        Submodule.span F {b ⟨k, ⟨0, hpos k⟩⟩ * b ⟨k, ⟨0, hpos k⟩⟩} := fun k ↦ by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (NonAssocAlgebra.mul_mem_mulSubmodule (Submodule.subset_span ⟨⟨0, hpos k⟩, rfl⟩)
        (Submodule.subset_span ⟨⟨0, hpos k⟩, rfl⟩))))
    rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
    have hx_supp : ∀ p : BlockIdx τ, p.1 ≠ k → b.repr x p = 0 := fun p hp ↦ by
      by_contra hnz
      have hmem : p ∈ EvolutionAlgebra.support b x := (EvolutionAlgebra.mem_support_iff).mpr hnz
      have hsub : (EvolutionAlgebra.support b x : Set (BlockIdx τ)) ⊆ {q | q.1 = k} := by
        rw [← EvolutionAlgebra.mem_span_image_iff_support_subset]
        have hEq : b '' {q : BlockIdx τ | q.1 = k} =
            Set.range (fun j : Fin (τ.get k).dim ↦ b ⟨k, j⟩) := by
          ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
          exact ⟨fun ⟨⟨k', j⟩, hk, hz⟩ ↦ by subst hk; exact ⟨j, hz⟩,
            fun ⟨j, hz⟩ ↦ ⟨⟨k, j⟩, rfl, hz⟩⟩
        rwa [hEq]
      exact hp (hsub hmem)
    rw [hb.mul_eq_sum_repr x y]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hp : p.1 = k
    · rcases p with ⟨k', j⟩; dsimp at hp; subst k'
      rw [hsq_eq k j]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [hx_supp p hp, zero_mul, zero_smul]; exact Submodule.zero_mem _
  have hnz : ∀ k : Fin τ.length, b ⟨k, ⟨0, hpos k⟩⟩ * b ⟨k, ⟨0, hpos k⟩⟩ ≠ 0 := fun k ↦
    (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd ⟨k, ⟨0, hpos k⟩⟩
  rw [isStandardDecomp_iff, isStandardDecompConditions_iff]
  refine ⟨blockSubmodule_isInternal M, fun k ↦ ?_, fun k ↦ by
    rw [hmul_k k, finrank_span_singleton (hnz k)], fun k₁ k₂ hne ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · have hEq : Set.range (fun j : Fin (τ.get k).dim ↦ b ⟨k, j⟩) =
        b '' {q : BlockIdx τ | q.1 = k} := by
      ext z; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hz⟩ ↦ ⟨⟨k, j⟩, rfl, hz⟩, fun ⟨⟨k', j⟩, hk, hz⟩ ↦ by subst hk; exact ⟨j, hz⟩⟩
    rw [blockSubmodule, hEq]; exact IsExtendingEvolutionSubspace.of_basis_image b hb _
  · rw [le_bot_iff.mp (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)]
    rw [Submodule.mem_bot, hb.mul_eq_sum_repr x y]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hmem_supp (k' : Fin τ.length) (z : colOfMatrix M) (hz : z ∈ blockSubmodule M k')
        (hpk : p.1 ≠ k') : b.repr z p = 0 := by
      by_contra hnz'
      have hsub : (EvolutionAlgebra.support b z : Set (BlockIdx τ)) ⊆ {q | q.1 = k'} := by
        rw [← EvolutionAlgebra.mem_span_image_iff_support_subset]
        have hEq : b '' {q : BlockIdx τ | q.1 = k'} =
            Set.range (fun j : Fin (τ.get k').dim ↦ b ⟨k', j⟩) := by
          ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
          exact ⟨fun ⟨⟨k'', j⟩, hk, hw⟩ ↦ by subst hk; exact ⟨j, hw⟩,
            fun ⟨j, hw⟩ ↦ ⟨⟨k', j⟩, rfl, hw⟩⟩
        rwa [hEq]
      exact hpk (hsub ((EvolutionAlgebra.mem_support_iff).mpr hnz'))
    by_cases hp1 : p.1 = k₁
    · rw [hmem_supp k₂ y hy (hp1.symm ▸ hne), mul_zero, zero_smul]
    · rw [hmem_supp k₁ x hx hp1, zero_mul, zero_smul]
  · rw [hmul_k k₁, hmul_k k₂, ← Submodule.span_union, Set.singleton_union]
    exact hspan2 k₁ k₂ hne ⟨0, hpos k₁⟩ ⟨0, hpos k₂⟩

/-- Explicit isomorphism identifying the `k`-th associated algebra of `blockSubmodule M` with
`(τ.get k).toAlg F iRoot` whenever the `k`-th diagonal block of `M` equals
`(τ.get k).toMatrix F iRoot`. -/
noncomputable def assocAlgEquivBlockToAlg {F : Type*} [Field F] {iRoot : F}
    {τ : List CanonicalRankOneType} {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hdiag : ∀ (k : Fin τ.length) (i j : Fin (τ.get k).dim),
      M ⟨k, i⟩ ⟨k, j⟩ = (τ.get k).toMatrix F iRoot i j)
    (k : Fin τ.length) :
    AssocAlg (blockSubmodule_isInternal M) k ≃ₙₐ[F] (τ.get k).toAlg F iRoot := by
  let hInt := blockSubmodule_isInternal M
  let b := colStdBasis M
  let g : Fin (τ.get k).dim → blockSubmodule M k := fun j ↦
    ⟨b ⟨k, j⟩, Submodule.subset_span ⟨j, rfl⟩⟩
  have hg_li : LinearIndependent F g := LinearIndependent.of_comp (blockSubmodule M k).subtype <|
    b.linearIndependent.comp (fun j ↦ ⟨k, j⟩) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have hg_top : ⊤ ≤ Submodule.span F (Set.range g) := fun ⟨y, hy⟩ _ ↦ by
    have hmap : (Submodule.span F (Set.range g)).map (blockSubmodule M k).subtype =
        blockSubmodule M k := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    obtain ⟨⟨z, hz⟩, hzs, hzeq⟩ := Submodule.mem_map.mp (hmap.symm ▸ hy)
    exact (Subtype.ext (by simpa using hzeq) : (⟨z, hz⟩ : blockSubmodule M k) = ⟨y, hy⟩) ▸ hzs
  let b_k : Module.Basis (Fin (τ.get k).dim) F (AssocAlg hInt k) :=
    (Module.Basis.mk hg_li hg_top).map (assocAlgLinearEquiv hInt k).symm
  have hb_k_coe (j : Fin (τ.get k).dim) :
      (assocAlgLinearEquiv hInt k (b_k j) : colOfMatrix M) = b ⟨k, j⟩ := by
    simp [b_k, g]
  have hb_k_nat : EvolutionAlgebra.IsNaturalBasis b_k := fun j₁ j₂ hj ↦
    (assocAlgLinearEquiv hInt k).injective <| by
      rw [assocAlgLinearEquiv_mul, hb_k_coe, hb_k_coe,
        isNaturalBasis_colStdBasis M ⟨k, j₁⟩ ⟨k, j₂⟩ (fun h ↦ hj (eq_of_heq (Sigma.mk.inj h).2)),
        map_zero, map_zero]
  have hmat : colStructureMatrix b_k = (τ.get k).toMatrix F iRoot := by
    have hproj_b : ∀ (k' : Fin τ.length) (j' : Fin (τ.get k').dim),
        decompProj hInt k (b ⟨k', j'⟩) =
          if hp : k' = k then
            ⟨b ⟨k', j'⟩, Submodule.subset_span ⟨hp ▸ j', by subst hp; rfl⟩⟩
          else 0 := fun k' j' ↦ by
      split_ifs with hp
      · subst hp; exact decompProj_mem_self hInt (Submodule.subset_span ⟨j', rfl⟩)
      · exact decompProj_mem_of_ne hInt hp (Submodule.subset_span ⟨j', rfl⟩)
    have hsq_k (j : Fin (τ.get k).dim) :
        b_k j * b_k j = ∑ i : Fin (τ.get k).dim, M ⟨k, i⟩ ⟨k, j⟩ • b_k i := by
      apply (assocAlgLinearEquiv hInt k).injective
      rw [assocAlgLinearEquiv_mul, hb_k_coe, mul_self_eq_sum_colStructureMatrix b ⟨k, j⟩,
        colStructureMatrix_stdBasis, map_sum, map_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Fintype.sum_eq_single k]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, hproj_b k i]; simp [b_k, g]
      · intro k' hk'; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, hproj_b k' i]; simp [hk']
    ext i j; rw [colStructureMatrix_apply, hsq_k j, map_sum]
    change (Finsupp.applyAddHom i)
      (∑ m : Fin (τ.get k).dim, b_k.repr (M ⟨k, m⟩ ⟨k, j⟩ • b_k m)) = _
    rw [map_sum]; simp [Finsupp.applyAddHom_apply, Module.Basis.repr_self, Finsupp.single_apply,
      hdiag k i j]
  exact hmat ▸ equivColOfMatrix b_k hb_k_nat

/-- Any valid sorted `τ` and `M` satisfying `IsBlockTraceMatrix F iRoot τ M` has
`deltaTrace F (colOfMatrix M) = τ`. -/
theorem deltaTrace_colOfMatrix_of_isBlockTraceMatrix {F : Type*} [Field F] {iRoot : F}
    (hi : iRoot ^ 2 = -1) {τ : List CanonicalRankOneType} (hsort : τ.Pairwise rankOneTypeGE)
    (hval : ∀ t ∈ τ, t.IsValid) {M : Matrix (BlockIdx τ) (BlockIdx τ) F}
    (hM : IsBlockTraceMatrix F iRoot τ M) :
    deltaTrace F (colOfMatrix M) = τ := by
  have hE := isStandardDecomp_blockSubmodule hval hM
  rw [deltaTrace_eq_decompDeltaTrace (isEvolutionAlgebra_colOfMatrix M) hM.2.2.1 hE,
    decompDeltaTrace_def]
  have htag : ∀ k : Fin τ.length,
      canonicalRankOneType F (AssocAlg hE.isInternal k) = τ.get k := fun k ↦
    (canonicalRankOneType_congr (assocAlgEquivBlockToAlg hM.1 k)).trans
      (canonicalRankOneType_toAlg hi (hval _ (List.get_mem τ k)))
  have hlist : List.ofFn (fun k : Fin τ.length ↦
      canonicalRankOneType F (AssocAlg hE.isInternal k)) = τ := by
    simp_rw [htag]; exact List.ofFn_get τ
  rw [hlist]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hsort

private theorem toMatrix_eq_zero_of_eq_O {R : Type*} [Zero R] [One R] {iRoot : R}
    {t : CanonicalRankOneType} {m : ℕ} (ht : t = .O m) (i j : Fin t.dim) :
    t.toMatrix R iRoot i j = 0 := by
  subst ht; rw [CanonicalRankOneType.toMatrix_O, zeroAlgMatrix_def]; rfl

private theorem toMatrix_col_const {R : Type*} [Zero R] [One R] {iRoot : R}
    {t : CanonicalRankOneType} (ht : ∀ m, t ≠ .O m) (p j j' : Fin t.dim) :
    t.toMatrix R iRoot p j = t.toMatrix R iRoot p j' := by
  cases t with
  | O m => exact (ht m rfl).elim
  | E m => rw [CanonicalRankOneType.toMatrix_E, eAlgMatrix_def]; rfl
  | I m => rw [CanonicalRankOneType.toMatrix_I, iAlgMatrix_def]; rfl

private theorem exists_canonical_block_basis {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E)
    (b₀ : Module.Basis (Σ k : Fin r, Fin (Module.finrank F (E k))) F A)
    (v₀ : Fin r → A) (hb₀ : EvolutionAlgebra.IsNaturalBasis b₀)
    (hadapt₀ : ∀ k, Submodule.span F (Set.range fun j ↦ b₀ ⟨k, j⟩) = E k)
    (hb₀_sq : ∀ k j, b₀ ⟨k, j⟩ * b₀ ⟨k, j⟩ = v₀ k) (k : Fin r) :
    ∃ (f : Module.Basis (Fin (canonicalRankOneType F (AssocAlg hE.isInternal k)).dim) F
          (AssocAlg hE.isInternal k)) (c : F),
      c ≠ 0 ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (assocAlgLinearEquiv hE.isInternal k (f j₁) : A) *
        (assocAlgLinearEquiv hE.isInternal k (f j₂) : A) = 0) ∧
      (∀ j, (assocAlgLinearEquiv hE.isInternal k (f j) : A) *
        (assocAlgLinearEquiv hE.isInternal k (f j) : A) = c • v₀ k) ∧
      colStructureMatrix f =
        (canonicalRankOneType F (AssocAlg hE.isInternal k)).toMatrix F iRoot := by
  let hInt := hE.isInternal
  let n_k := Module.finrank F (E k)
  let t_k := canonicalRankOneType F (AssocAlg hInt k)
  have hdim_eq : t_k.dim = n_k := by rw [canonicalRankOneType_dim, finrank_assocAlg]
  have hn_pos : 0 < n_k := hdim_eq ▸ (isValid_canonicalRankOneType_assocAlg hnd hE k).dim_pos
  let g₀ : Fin n_k → E k := fun j ↦ ⟨b₀ ⟨k, j⟩, hadapt₀ k ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  have hg₀_li : LinearIndependent F g₀ := LinearIndependent.of_comp (E k).subtype <|
    b₀.linearIndependent.comp (fun j ↦ ⟨k, j⟩) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have hg₀_top : ⊤ ≤ Submodule.span F (Set.range g₀) := fun ⟨y, hy⟩ _ ↦ by
    have hmap : (Submodule.span F (Set.range g₀)).map (E k).subtype = E k := by
      rw [Submodule.map_span, ← Set.range_comp]; exact hadapt₀ k
    obtain ⟨⟨z, hz⟩, hzs, hzeq⟩ := Submodule.mem_map.mp (hmap.symm ▸ hy)
    exact (Subtype.ext (by simpa using hzeq) : (⟨z, hz⟩ : E k) = ⟨y, hy⟩) ▸ hzs
  let b₀_k : Module.Basis (Fin n_k) F (AssocAlg hInt k) :=
    (Module.Basis.mk hg₀_li hg₀_top).map (assocAlgLinearEquiv hInt k).symm
  have hb₀_k_coe (j : Fin n_k) : (assocAlgLinearEquiv hInt k (b₀_k j) : A) = b₀ ⟨k, j⟩ := by
    simp [b₀_k, g₀]
  let β : AssocAlg hInt k → AssocAlg hInt k → F := fun x y ↦
    ∑ j : Fin n_k, b₀_k.repr x j * b₀_k.repr y j
  have hmul_A (x y : AssocAlg hInt k) :
      (assocAlgLinearEquiv hInt k x : A) * (assocAlgLinearEquiv hInt k y : A) =
        β x y • v₀ k := by
    have hx : (assocAlgLinearEquiv hInt k x : A) = ∑ j : Fin n_k, b₀_k.repr x j • b₀ ⟨k, j⟩ := by
      have h := congrArg (fun z : AssocAlg hInt k ↦ (assocAlgLinearEquiv hInt k z : A))
        (b₀_k.sum_repr x)
      rw [map_sum] at h; simpa only [Submodule.coe_sum, map_smul, SetLike.val_smul,
        hb₀_k_coe] using h.symm
    have hy : (assocAlgLinearEquiv hInt k y : A) = ∑ j : Fin n_k, b₀_k.repr y j • b₀ ⟨k, j⟩ := by
      have h := congrArg (fun z : AssocAlg hInt k ↦ (assocAlgLinearEquiv hInt k z : A))
        (b₀_k.sum_repr y)
      rw [map_sum] at h; simpa only [Submodule.coe_sum, map_smul, SetLike.val_smul,
        hb₀_k_coe] using h.symm
    rw [hx, hy, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hb₀_sq k i]
    · intro j _ hji
      rw [smul_mul_assoc, mul_smul_comm, hb₀ ⟨k, i⟩ ⟨k, j⟩ (fun h ↦ hji.symm (eq_of_heq
        (Sigma.mk.inj h).2)), smul_zero, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let w_k : AssocAlg hInt k := (assocAlgLinearEquiv hInt k).symm (decompProj hInt k (v₀ k))
  have hmul_assoc (x y : AssocAlg hInt k) : x * y = β x y • w_k :=
    (assocAlgLinearEquiv hInt k).injective <| by
      rw [assocAlgLinearEquiv_mul, hmul_A x y, map_smul, map_smul,
        LinearEquiv.apply_symm_apply]
  rcases assocAlg_zero_or_isNonDegenerate hnd hE k with h0 | ⟨hnd_k, hsq_k⟩
  · obtain ⟨φ₀⟩ := h0
    have ht_eq : t_k = .O n_k :=
      (canonicalRankOneType_congr φ₀).trans (canonicalRankOneType_matZeroAlg F n_k)
    have hw0 : w_k = 0 := by
      have h0' : b₀_k ⟨0, hn_pos⟩ * b₀_k ⟨0, hn_pos⟩ = 0 := φ₀.injective (by simp)
      rw [hmul_assoc] at h0'
      have hβ1 : β (b₀_k ⟨0, hn_pos⟩) (b₀_k ⟨0, hn_pos⟩) = 1 := by
        simp [β, b₀_k.repr_self, Finsupp.single_apply]
      rwa [hβ1, one_smul] at h0'
    let f : Module.Basis (Fin t_k.dim) F (AssocAlg hInt k) := b₀_k.reindex (finCongr hdim_eq.symm)
    refine ⟨f, 1, one_ne_zero, fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, ?_⟩
    · simp only [f, Module.Basis.reindex_apply, hb₀_k_coe]
      exact hb₀ ⟨k, _⟩ ⟨k, _⟩ fun h ↦ hj ((finCongr hdim_eq.symm).symm.injective
        (eq_of_heq (Sigma.mk.inj h).2))
    · simp only [f, Module.Basis.reindex_apply, hb₀_k_coe, hb₀_sq, one_smul]
    · ext i j; rw [colStructureMatrix_apply, hmul_assoc, hw0, smul_zero, map_zero,
        Finsupp.zero_apply]
      exact (toMatrix_eq_zero_of_eq_O ht_eq i j).symm
  · obtain ⟨φ⟩ := equiv_toAlg_canonicalRankOneType hchar hi (isEvolutionAlgebra_assocAlg hE k)
      (Or.inr ⟨hnd_k, hsq_k⟩)
    let f : Module.Basis (Fin t_k.dim) F (AssocAlg hInt k) :=
      (colStdBasis (t_k.toMatrix F iRoot)).map (NonAssocAlgebra.toLinearEquiv φ.symm)
    have hw_nz : w_k ≠ 0 := fun hw0 ↦ by
      have h0 : b₀_k ⟨0, hn_pos⟩ * b₀_k ⟨0, hn_pos⟩ = 0 := by rw [hmul_assoc, hw0, smul_zero]
      exact (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b₀_k fun j₁ j₂ hj ↦ by
        rw [hmul_assoc, hw0, smul_zero]).mp hnd_k ⟨0, hn_pos⟩ h0
    have hne_sq : NonAssocAlgebra.squareSubmodule F (AssocAlg hInt k) ≠ ⊥ := fun h0 ↦ by
      rw [h0, finrank_bot] at hsq_k; omega
    have ht_ne_O : ∀ m, t_k ≠ .O m := fun m hm ↦ by
      by_cases h2 : NonAssocAlgebra.mulSubmodule F
          (NonAssocAlgebra.squareSubmodule F (AssocAlg hInt k))
          (NonAssocAlgebra.squareSubmodule F (AssocAlg hInt k)) = ⊥
      · rw [show t_k = canonicalRankOneType F (AssocAlg hInt k) from rfl,
          canonicalRankOneType_eq_I hne_sq h2] at hm
        exact nomatch hm
      · rw [show t_k = canonicalRankOneType F (AssocAlg hInt k) from rfl,
          canonicalRankOneType_eq_E hne_sq h2] at hm
        exact nomatch hm
    have hf_sq_assoc (j : Fin t_k.dim) :
        f j * f j = f ⟨0, (isValid_canonicalRankOneType_assocAlg hnd hE k).dim_pos⟩ *
          f ⟨0, (isValid_canonicalRankOneType_assocAlg hnd hE k).dim_pos⟩ := by
      simp only [f, Module.Basis.map_apply, NonAssocAlgebra.toLinearEquiv_apply, ← map_mul φ.symm]
      congr 1; funext p
      rw [colStdBasis_mul_self_apply, colStdBasis_mul_self_apply]
      exact toMatrix_col_const ht_ne_O p j _
    let j0 : Fin t_k.dim := ⟨0, (isValid_canonicalRankOneType_assocAlg hnd hE k).dim_pos⟩
    have hf_nat : EvolutionAlgebra.IsNaturalBasis f := fun j₁ j₂ hj ↦ by
      simp only [f, Module.Basis.map_apply, NonAssocAlgebra.toLinearEquiv_apply, ← map_mul φ.symm,
        isNaturalBasis_colStdBasis _ j₁ j₂ hj, map_zero]
    have hβ_zero (j₁ j₂ : Fin t_k.dim) (hj : j₁ ≠ j₂) : β (f j₁) (f j₂) = 0 := by
      have h0 := hf_nat j₁ j₂ hj; rw [hmul_assoc, smul_eq_zero] at h0
      exact h0.resolve_right hw_nz
    have hβ_const (j : Fin t_k.dim) : β (f j) (f j) = β (f j0) (f j0) := by
      have h := hf_sq_assoc j; rw [hmul_assoc, hmul_assoc] at h
      have hsub : (β (f j) (f j) - β (f j0) (f j0)) • w_k = 0 := by
        rw [sub_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_nz)
    have hβ_nz : β (f j0) (f j0) ≠ 0 := fun h0 ↦ by
      have hsq0 : f j0 * f j0 = 0 := by rw [hmul_assoc, h0, zero_smul]
      exact (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero f hf_nat).mp hnd_k j0 hsq0
    refine ⟨f, β (f j0) (f j0), hβ_nz, fun j₁ j₂ hj ↦ by rw [hmul_A, hβ_zero j₁ j₂ hj, zero_smul],
      fun j ↦ by rw [hmul_A, hβ_const j], ?_⟩
    ext i j; rw [colStructureMatrix_apply, Module.Basis.map_repr]
    have hinv_apply (z : t_k.toAlg F iRoot) :
        (NonAssocAlgebra.toLinearEquiv φ.symm).symm (φ.symm z) = z :=
      (NonAssocAlgebra.toLinearEquiv φ.symm).symm_apply_eq.mpr rfl
    change (colStdBasis (t_k.toMatrix F iRoot)).repr
      ((NonAssocAlgebra.toLinearEquiv φ.symm).symm (f j * f j)) i = _
    rw [show f j * f j = φ.symm (colStdBasis (t_k.toMatrix F iRoot) j *
        colStdBasis (t_k.toMatrix F iRoot) j) by
      simp [f, NonAssocAlgebra.toLinearEquiv_apply], hinv_apply,
      colStdBasis_repr_apply, colStdBasis_mul_self_apply]

private theorem toMatrix_cast {R : Type*} [Zero R] [One R] (iRoot : R)
    {t₁ t₂ : CanonicalRankOneType} (ht : t₁ = t₂) (i j : Fin t₂.dim) :
    t₁.toMatrix R iRoot (Fin.cast (by rw [ht]) i) (Fin.cast (by rw [ht]) j) =
      t₂.toMatrix R iRoot i j := by
  subst ht; rfl

/-- Theorem: every finite-dimensional non-degenerate evolution algebra `A` over an
algebraically closed field of characteristic `≠ 2` with `deltaTrace F A = τ` admits a natural
basis `b : Module.Basis (BlockIdx τ) F A` whose structure matrix `colStructureMatrix b` satisfies
`IsBlockTraceMatrix F iRoot τ (colStructureMatrix b)` (diagonal blocks `(τ.get k).toMatrix F iRoot`,
repeated columns inside each block, non-degeneracy, and two-dimensional spans of distinct block
columns). -/
theorem exists_blockStructureMatrix_of_deltaTrace {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {τ : List CanonicalRankOneType} (hτ : deltaTrace F A = τ) :
    ∃ (b : Module.Basis (BlockIdx τ) F A) (v : Fin τ.length → A),
      EvolutionAlgebra.IsNaturalBasis b ∧
      IsBlockTraceMatrix F iRoot τ (colStructureMatrix b) ∧
      (∀ (k : Fin τ.length) (j : Fin (τ.get k).dim), b ⟨k, j⟩ * b ⟨k, j⟩ = v k) ∧
      (∀ k : Fin τ.length, v k ≠ 0) ∧
      (∀ k₁ k₂ : Fin τ.length, k₁ ≠ k₂ →
        Module.finrank F (Submodule.span F {v k₁, v k₂}) = 2) := by
  obtain ⟨r, E, hE, _, hofFn⟩ := exists_antitone_trace_isStandardDecomp hEvo hnd
  rw [hτ] at hofFn
  have hr : r = τ.length := by have := congrArg List.length hofFn; simpa using this
  subst hr
  have htag : ∀ k : Fin τ.length, canonicalRankOneType F (AssocAlg hE.isInternal k) = τ.get k :=
    fun k ↦ by
      have hget := congrArg (fun l ↦ l[k.val]?) hofFn
      have hlen : k.val < (List.ofFn fun i ↦
          canonicalRankOneType F (AssocAlg hE.isInternal i)).length := by simp
      simp only [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem k.isLt, Option.some.injEq,
        List.getElem_ofFn] at hget
      exact hget
  obtain ⟨b₀, v₀, hb₀, hv₀_nz, hadapt₀, hb₀_sq, _, hv₀_span⟩ :=
    exists_blockRepeated_naturalBasis hnd hE
  choose f c hc_nz hf_ortho hf_sq hf_mat using fun k ↦
    exists_canonical_block_basis hchar hi hnd hE b₀ v₀ hb₀ hadapt₀ hb₀_sq k
  let f' : ∀ k : Fin τ.length, Module.Basis (Fin (τ.get k).dim) F (AssocAlg hE.isInternal k) :=
    fun k ↦ (f k).reindex (finCongr (by rw [htag k]))
  have hf'_apply (k : Fin τ.length) (j : Fin (τ.get k).dim) :
      f' k j = f k ((finCongr (by rw [htag k])).symm j) := Module.Basis.reindex_apply _ _ _
  let bvec : BlockIdx τ → A := fun p ↦ (assocAlgLinearEquiv hE.isInternal p.1 (f' p.1 p.2) : A)
  have hbvec_mem (k : Fin τ.length) (j : Fin (τ.get k).dim) : bvec ⟨k, j⟩ ∈ E k :=
    (assocAlgLinearEquiv hE.isInternal k (f' k j)).2
  have hli : LinearIndependent F bvec := by
    rw [Fintype.linearIndependent_iff]; intro g hg ⟨k₀, j₀⟩
    have hproj := congrArg (decompProj hE.isInternal k₀) hg
    rw [map_zero, ← Finset.univ_sigma_univ, Finset.sum_sigma, map_sum,
      Fintype.sum_eq_single k₀] at hproj
    · have hsum_k₀ : decompProj hE.isInternal k₀
          (∑ j : Fin (τ.get k₀).dim, g ⟨k₀, j⟩ • bvec ⟨k₀, j⟩) =
          assocAlgLinearEquiv hE.isInternal k₀ (∑ j : Fin (τ.get k₀).dim, g ⟨k₀, j⟩ • f' k₀ j) := by
        rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, decompProj_mem_self hE.isInternal (hbvec_mem k₀ j)]
      rw [hsum_k₀] at hproj
      exact Fintype.linearIndependent_iff.mp (f' k₀).linearIndependent (fun j ↦ g ⟨k₀, j⟩)
        ((assocAlgLinearEquiv hE.isInternal k₀).injective (by simpa using hproj)) j₀
    · intro k hk; rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, decompProj_mem_of_ne hE.isInternal hk (hbvec_mem k j), smul_zero]
  have htop : ⊤ ≤ Submodule.span F (Set.range bvec) := by
    rw [← hE.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun k ↦ ?_
    have hspan_k : Submodule.span F (Set.range fun j : Fin (τ.get k).dim ↦ bvec ⟨k, j⟩) = E k := by
      have hrange : Set.range (fun j : Fin (τ.get k).dim ↦ bvec ⟨k, j⟩) =
          ((E k).subtype.comp (assocAlgLinearEquiv hE.isInternal k).toLinearMap) ''
            Set.range (f' k) := by ext x; simp [bvec]
      rw [hrange, ← Submodule.map_span, (f' k).span_eq, Submodule.map_top,
        LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    exact hspan_k ▸ Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ⟨⟨k, j⟩, hj⟩
  let b : Module.Basis (BlockIdx τ) F A := Module.Basis.mk hli htop
  have hb_apply (p : BlockIdx τ) : b p = bvec p := Module.Basis.mk_apply hli htop p
  have hb_nat : EvolutionAlgebra.IsNaturalBasis b := fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hp ↦ by
    rw [hb_apply, hb_apply]; by_cases hk : k₁ = k₂
    · subst hk
      dsimp [bvec]; rw [hf'_apply k₁ j₁, hf'_apply k₁ j₂]
      exact hf_ortho k₁ _ _ fun h ↦
        hp (congrArg (Sigma.mk k₁) (Fin.ext (by simpa [finCongr] using congrArg Fin.val h)))
    · have hmem := NonAssocAlgebra.mul_mem_mulSubmodule (hbvec_mem k₁ j₁) (hbvec_mem k₂ j₂)
      rwa [hE.conditions.mul_eq_bot k₁ k₂ hk, Submodule.mem_bot] at hmem
  let v : Fin τ.length → A := fun k ↦ c k • v₀ k
  have hb_sq (k : Fin τ.length) (j : Fin (τ.get k).dim) : b ⟨k, j⟩ * b ⟨k, j⟩ = v k := by
    rw [hb_apply]; dsimp [bvec]; rw [hf'_apply k j]; exact hf_sq k _
  have hv_nz (k : Fin τ.length) : v k ≠ 0 := smul_ne_zero (hc_nz k) (hv₀_nz k)
  have hv_span (k₁ k₂ : Fin τ.length) (hk : k₁ ≠ k₂) :
      Module.finrank F (Submodule.span F {v k₁, v k₂}) = 2 := by
    have hEq : Submodule.span F {v k₁, v k₂} = Submodule.span F {v₀ k₁, v₀ k₂} := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ (rfl | rfl)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
      · rintro _ (rfl | rfl)
        · rw [show v₀ k₁ = (c k₁)⁻¹ • v k₁ by simp [v, hc_nz k₁]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
        · rw [show v₀ k₂ = (c k₂)⁻¹ • v k₂ by simp [v, hc_nz k₂]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
    rw [hEq]; exact hv₀_span k₁ k₂ hk
  have hdiag (k : Fin τ.length) (i j : Fin (τ.get k).dim) :
      colStructureMatrix b ⟨k, i⟩ ⟨k, j⟩ = (τ.get k).toMatrix F iRoot i j := by
    have hproj_sq : assocAlgLinearEquiv hE.isInternal k (f' k j * f' k j) =
        ∑ m : Fin (τ.get k).dim, colStructureMatrix b ⟨k, m⟩ ⟨k, j⟩ •
          assocAlgLinearEquiv hE.isInternal k (f' k m) := by
      rw [assocAlgLinearEquiv_mul,
        show (assocAlgLinearEquiv hE.isInternal k (f' k j) : A) = b ⟨k, j⟩ from
          (hb_apply ⟨k, j⟩).symm,
        mul_self_eq_sum_colStructureMatrix b ⟨k, j⟩, map_sum, ← Finset.univ_sigma_univ,
        Finset.sum_sigma, Fintype.sum_eq_single k]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, hb_apply, decompProj_mem_self hE.isInternal (hbvec_mem k m)]
      · intro k' hk'; refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [map_smul, hb_apply, decompProj_mem_of_ne hE.isInternal hk' (hbvec_mem k' m), smul_zero]
    have hsq_alg : f' k j * f' k j =
        ∑ m : Fin (τ.get k).dim, colStructureMatrix b ⟨k, m⟩ ⟨k, j⟩ • f' k m :=
      (assocAlgLinearEquiv hE.isInternal k).injective (by simpa [map_sum, map_smul] using hproj_sq)
    have hcol : colStructureMatrix b ⟨k, i⟩ ⟨k, j⟩ = colStructureMatrix (f' k) i j := by
      rw [colStructureMatrix_apply (f' k), hsq_alg, map_sum]
      change colStructureMatrix b ⟨k, i⟩ ⟨k, j⟩ = (Finsupp.applyAddHom i)
        (∑ m, (f' k).repr (colStructureMatrix b ⟨k, m⟩ ⟨k, j⟩ • f' k m))
      rw [map_sum]; simp [Finsupp.applyAddHom_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hcol]
    have hre : colStructureMatrix (f' k) i j =
        colStructureMatrix (f k) (Fin.cast (by rw [htag k]) i) (Fin.cast (by rw [htag k]) j) := by
      rw [colStructureMatrix_apply, colStructureMatrix_apply]
      simp only [f', Module.Basis.reindex_apply, Module.Basis.repr_reindex,
        Finsupp.equivMapDomain_apply]
      rfl
    rw [hre, hf_mat k, toMatrix_cast iRoot (htag k) i j]
  refine ⟨b, v, hb_nat, ⟨hdiag, fun p k j₁ j₂ ↦ by
    rw [colStructureMatrix_apply, colStructureMatrix_apply, hb_sq, hb_sq], ?_, ?_⟩,
    hb_sq, hv_nz, hv_span⟩
  · exact (NonAssocAlgebra.isNonDegenerate_congr (equivColOfMatrix b hb_nat)).mp hnd
  · intro k₁ k₂ hk j₁ j₂
    let φ := equivColOfMatrix b hb_nat
    have hφ (k : Fin τ.length) (j : Fin (τ.get k).dim) :
        φ (v k) = colStdBasis (colStructureMatrix b) ⟨k, j⟩ *
          colStdBasis (colStructureMatrix b) ⟨k, j⟩ := by
      rw [← hb_sq k j, map_mul φ]; simp [φ]
    have hmap : (Submodule.span F {v k₁, v k₂}).map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap =
        Submodule.span F (insert
          (colStdBasis (colStructureMatrix b) ⟨k₁, j₁⟩ *
            colStdBasis (colStructureMatrix b) ⟨k₁, j₁⟩)
          {colStdBasis (colStructureMatrix b) ⟨k₂, j₂⟩ *
            colStdBasis (colStructureMatrix b) ⟨k₂, j₂⟩}) := by
      rw [Submodule.map_span, Set.image_pair]
      simp only [LinearEquiv.coe_coe, NonAssocAlgebra.toLinearEquiv_apply, hφ k₁ j₁, hφ k₂ j₂]
    rw [← hmap, (Submodule.equivMapOfInjective (NonAssocAlgebra.toLinearEquiv φ).toLinearMap
      (NonAssocAlgebra.toLinearEquiv φ).injective _).symm.finrank_eq]
    exact hv_span k₁ k₂ hk

end BlockNormalForm

end Papers.arxiv_2303_00862
